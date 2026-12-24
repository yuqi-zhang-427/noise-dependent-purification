import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ProjectedPurification.WelchGeometry
import ProjectedPurification.GainPurityStability

/-!
# ProjectedPurification.PurificationAndLocation

Domain 3 of the formal verification suite for *Noise-Dependent Purification in Projected Quantum
Ensembles* (Appendix A, Theorems A.3–A.7, Corollary A.5, and Proposition A.8):
1. Exact pointwise rational convexity identity, Born-averaged purity lift, linear signal-weight
   conservation `E_Born[w] = 1 - ε`, variance identity `Δ = Var_Born(w)`, total-variation and
   variance bounds, and universal upper bound `ε(1 - ε)`.
2. Exact squared-Born versus Born probability–purity covariance identity and response-sign
   taxonomy (zero, negative, and unconditional positive dominance under global depolarization).
3. Four-qubit single-state negative/zero/positive noise-location switch witness (Corollary A.5).
4. Exact traceless-block noise-location invariance `C(Q - 1/D_A)` and Joint > Data-only
   dominance for arbitrary mixed initial states (Theorem A.6).
5. Variance-only two-copy matched statistics, equal-variance invariance, higher-moment
   Born-average separation witness (Theorem A.7), and twin-copy SWAP mismatch bound (Prop. A.8).
-/

namespace ProjectedPurification

open scoped BigOperators

/-- Born-weighted signal-squared kernel `ψ_ε(g) = (1-ε)² g² / ((1-ε)g + ε)`. -/
noncomputable def psiKernel (ε g : ℝ) : ℝ :=
  ((1 - ε) ^ 2 * g ^ 2) / ((1 - ε) * g + ε)

/-- Born-averaged purity over branch set `s` with gain profile `g : ι → ℝ`. -/
noncomputable def bornAvgPurity (P_post D ε : ℝ) {ι : Type*} (s : Finset ι) (g : ι → ℝ) : ℝ :=
  P_post * ((1 / D) + (1 - 1 / D) * ((∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ)))

/-- Flat-gain baseline (`g ≡ 1`, equal-gate-count full-support Clifford / isometric). -/
noncomputable def flatPurity (P_post D ε : ℝ) : ℝ :=
  branchPurityTwoStage P_post D 1 ε

/-- Empirical gain anti-flatness (variance) `V(g) = (1/|s|) ∑ (g_i - 1)²`. -/
noncomputable def gainVariance {ι : Type*} (s : Finset ι) (g : ι → ℝ) : ℝ :=
  (∑ i ∈ s, (g i - 1) ^ 2) / (s.card : ℝ)

/-- Exact two-copy matched-branch coherent weight `W_match²(ε, V)`. -/
noncomputable def matchedPurityWeight (ε V : ℝ) : ℝ :=
  ((1 - ε) ^ 2 * (1 + V)) / ((1 - ε) ^ 2 * (1 + V) + ε * (2 - ε))

/-- **Theorem A.3a (Exact Pointwise Rational Convexity Identity)**:
For all `g ≥ 0` and `0 < ε < 1`, the gap above the supporting tangent line at `g = 1`
equals the exact rational square `ε² (1-ε)² (g-1)² / ((1-ε)g + ε)`. -/
theorem psi_exact_rational_identity {g ε : ℝ} (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    psiKernel ε g - (1 - ε) ^ 2 - (1 - ε) ^ 2 * (1 + ε) * (g - 1) =
      (ε ^ 2 * (1 - ε) ^ 2 * (g - 1) ^ 2) / ((1 - ε) * g + ε) := by
  unfold psiKernel
  have hd : (1 - ε) * g + ε ≠ 0 := ne_of_gt (denom_pos hg hε0 hε1)
  field_simp
  ring

/-- Pointwise non-negativity and exact strict positivity away from `g = 1`. -/
theorem psi_tangent_gap_nonneg {g ε : ℝ} (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 ≤ (ε ^ 2 * (1 - ε) ^ 2 * (g - 1) ^ 2) / ((1 - ε) * g + ε) := by
  exact div_nonneg (by positivity) (le_of_lt (denom_pos hg hε0 hε1))

/-- **Theorem A.3b (Exact Born-Averaged Purification Lift Identity)**:
Averaging over any gain profile `g` with mean `1` cancels the linear tangent term identically. -/
theorem bornAvg_exact_boost_identity {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (P_post D ε : ℝ) (hS : s.Nonempty) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hmean : ∑ i ∈ s, g i = (s.card : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    bornAvgPurity P_post D ε s g - flatPurity P_post D ε =
      P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) *
        ((∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) / (s.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hflat : flatPurity P_post D ε = P_post * ((1 / D) + (1 - 1 / D) * (1 - ε) ^ 2) := by
    unfold flatPurity branchPurityTwoStage branchPurityPre
    rw [signalWeight_at_one]
  have hlin_zero : ∑ i ∈ s, (g i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hmean, sub_self]
  have hsum_psi :
      ∑ i ∈ s, psiKernel ε (g i) - (s.card : ℝ) * (1 - ε) ^ 2 =
        (ε ^ 2 * (1 - ε) ^ 2) * ∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε) := by
    have hpt : ∀ i ∈ s, psiKernel ε (g i) =
        (1 - ε) ^ 2 + (1 - ε) ^ 2 * (1 + ε) * (g i - 1) +
          (ε ^ 2 * (1 - ε) ^ 2) * ((g i - 1) ^ 2 / ((1 - ε) * g i + ε)) := by
      intro i hi
      have hid := psi_exact_rational_identity (hg i hi) hε0 hε1
      have : (ε ^ 2 * (1 - ε) ^ 2 * (g i - 1) ^ 2) / ((1 - ε) * g i + ε) =
          (ε ^ 2 * (1 - ε) ^ 2) * ((g i - 1) ^ 2 / ((1 - ε) * g i + ε)) := by ring
      linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hlin_zero, mul_zero, add_zero,
        ← Finset.mul_sum]
    ring
  rw [hflat]
  unfold bornAvgPurity
  have hdiv : (∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ) - (1 - ε) ^ 2 =
      (ε ^ 2 * (1 - ε) ^ 2) * ((∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) / (s.card : ℝ)) := by
    field_simp [hcard_ne]
    linarith
  calc P_post * (1 / D + (1 - 1 / D) * ((∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ))) -
        P_post * (1 / D + (1 - 1 / D) * (1 - ε) ^ 2)
      = P_post * (1 - 1 / D) * ((∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ) - (1 - ε) ^ 2) := by ring
    _ = P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) *
          ((∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) / (s.card : ℝ)) := by
        rw [hdiv]; ring

/-- **Theorem A.3c (Global Variational Minimum — Strict Jensen Purification)**:
For every non-negative gain distribution with mean `1`, Born-averaged purity is never below
the flat-Clifford baseline, and equals it **iff** `g_i = 1` identically (zero anti-flatness). -/
theorem bornAvg_ge_flat {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {P_post D ε : ℝ} (hP : 0 < P_post) (hD : 1 < D) (hS : s.Nonempty)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hmean : ∑ i ∈ s, g i = (s.card : ℝ))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    flatPurity P_post D ε ≤ bornAvgPurity P_post D ε s g := by
  have hboost := bornAvg_exact_boost_identity s g P_post D ε hS hg hmean hε0 hε1
  have hcoeff : 0 < 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  have hsum_nn : 0 ≤ ∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε) :=
    Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (le_of_lt (denom_pos (hg i hi) hε0 hε1))
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hrhs : 0 ≤ P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) *
      ((∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) / (s.card : ℝ)) := by
    have h1 : 0 ≤ 1 - ε := by linarith
    positivity
  linarith

theorem bornAvg_eq_flat_iff_constant {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {P_post D ε : ℝ} (hP : 0 < P_post) (hD : 1 < D) (hS : s.Nonempty)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hmean : ∑ i ∈ s, g i = (s.card : ℝ))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    bornAvgPurity P_post D ε s g = flatPurity P_post D ε ↔ ∀ i ∈ s, g i = 1 := by
  have hboost := bornAvg_exact_boost_identity s g P_post D ε hS hg hmean hε0 hε1
  have hcoeff : 0 < 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hpref_pos : 0 < P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) := by positivity
  have hterm_nn : ∀ i ∈ s, 0 ≤ (g i - 1) ^ 2 / ((1 - ε) * g i + ε) := fun i hi =>
    div_nonneg (sq_nonneg _) (le_of_lt (denom_pos (hg i hi) hε0 hε1))
  constructor
  · intro heq i hi
    have hzero_rhs : P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) *
        ((∑ j ∈ s, (g j - 1) ^ 2 / ((1 - ε) * g j + ε)) / (s.card : ℝ)) = 0 := by linarith
    have hsum0 : ∑ j ∈ s, (g j - 1) ^ 2 / ((1 - ε) * g j + ε) = 0 := by
      have hdiv0 := (mul_eq_zero.mp hzero_rhs).resolve_left (ne_of_gt hpref_pos)
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt hcard_pos)
    have hi0 : (g i - 1) ^ 2 / ((1 - ε) * g i + ε) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i hi
    have hsq0 : (g i - 1) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hi0).resolve_right (ne_of_gt (denom_pos (hg i hi) hε0 hε1))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hconst
    have hsum0 : ∑ j ∈ s, (g j - 1) ^ 2 / ((1 - ε) * g j + ε) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hconst j hj, sub_self, zero_pow two_ne_zero, zero_div]
    rw [hsum0, zero_div, mul_zero] at hboost
    linarith

/-- General weighted Cauchy–Schwarz helper:
`(∑ |a_i|)² ≤ (∑ a_i² / b_i) · (∑ b_i)` for `b_i > 0`. -/
lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, |a i|) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2 / b i) * (∑ i ∈ s, b i) := by
  have h1 : ∀ i ∈ s, |a i| = (|a i| / Real.sqrt (b i)) * Real.sqrt (b i) := by
    intro i hi
    have hsq : Real.sqrt (b i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hb i hi))
    field_simp
  rw [Finset.sum_congr rfl h1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |a i| / Real.sqrt (b i)) (fun i => Real.sqrt (b i))
  have hl : ∑ i ∈ s, (|a i| / Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, (a i) ^ 2 / b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt (hb i hi))]
  have hr : ∑ i ∈ s, (Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, b i := by
    refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (le_of_lt (hb i hi))
  rw [hl, hr] at hcs
  exact hcs

/-- **Theorem A.3d (Distribution-Free Total-Variation Anti-Flatness Lower Bound)**:
Because `mean((1-ε)g + ε) = 1` identically, Cauchy–Schwarz gives a universal lower bound
requiring no `g_max` assumption. -/
theorem bornAvg_tv_lower_bound {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {P_post D ε : ℝ} (hP : 0 < P_post) (hD : 1 < D) (hS : s.Nonempty)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hmean : ∑ i ∈ s, g i = (s.card : ℝ))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) * (((∑ i ∈ s, |g i - 1|) / (s.card : ℝ)) ^ 2) ≤
      bornAvgPurity P_post D ε s g - flatPurity P_post D ε := by
  rw [bornAvg_exact_boost_identity s g P_post D ε hS hg hmean hε0 hε1]
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcoeff : 0 < 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  have hpref_nn : 0 ≤ P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) := by
    have h1ε : 0 ≤ 1 - ε := by linarith
    positivity
  have hsum_b : ∑ i ∈ s, ((1 - ε) * g i + ε) = (s.card : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmean, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcs := weighted_cauchy_schwarz s (fun i => g i - 1) (fun i => (1 - ε) * g i + ε)
    (fun i hi => denom_pos (hg i hi) hε0 hε1)
  rw [hsum_b] at hcs
  have hcore : ((∑ i ∈ s, |g i - 1|) / (s.card : ℝ)) ^ 2 ≤
      (∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) / (s.card : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcard_pos) hcard_pos]
    nlinarith
  exact mul_le_mul_of_nonneg_left hcore hpref_nn

/-- **Theorem A.3e (Variance-Controlled Lower and Upper Bounds)**:
`ε²(1-ε)²/((1-ε)g_max + ε) · V ≤ ΔP_Born / [P_post(1-1/D)] ≤ ε(1-ε)² · V`. -/
theorem bornAvg_var_lower_bound {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {P_post D ε g_max : ℝ} (hP : 0 < P_post) (hD : 1 < D) (hS : s.Nonempty)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hgmax : ∀ i ∈ s, g i ≤ g_max)
    (hmean : ∑ i ∈ s, g i = (s.card : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    P_post * (1 - 1 / D) * ((ε ^ 2 * (1 - ε) ^ 2) / ((1 - ε) * g_max + ε)) * gainVariance s g ≤
      bornAvgPurity P_post D ε s g - flatPurity P_post D ε := by
  rw [bornAvg_exact_boost_identity s g P_post D ε hS hg hmean hε0 hε1]
  unfold gainVariance
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcoeff : 0 < 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  obtain ⟨i0, hi0⟩ := hS
  have hgmax_nn : 0 ≤ g_max := le_trans (hg i0 hi0) (hgmax i0 hi0)
  have hdmax_pos : 0 < (1 - ε) * g_max + ε := denom_pos hgmax_nn hε0 hε1
  have hpt : ∀ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g_max + ε) ≤ (g i - 1) ^ 2 / ((1 - ε) * g i + ε) := by
    intro i hi
    have hd_pos := denom_pos (hg i hi) hε0 hε1
    have hle : (1 - ε) * g i + ε ≤ (1 - ε) * g_max + ε := by
      have : (1 - ε) * g i ≤ (1 - ε) * g_max := mul_le_mul_of_nonneg_left (hgmax i hi) (by linarith)
      linarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) hd_pos hle
  have hsum_ge : (∑ i ∈ s, (g i - 1) ^ 2) / (((1 - ε) * g_max + ε) * (s.card : ℝ)) ≤
      (∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) / (s.card : ℝ) := by
    have h1 : ∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g_max + ε) ≤
        ∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε) := Finset.sum_le_sum hpt
    rw [← Finset.sum_div] at h1
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hcard_pos)
    rwa [div_div] at h2
  have hpref_nn : 0 ≤ P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) := by
    have h1ε : 0 ≤ 1 - ε := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_ge hpref_nn
  have heq : P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) *
        ((∑ i ∈ s, (g i - 1) ^ 2) / (((1 - ε) * g_max + ε) * (s.card : ℝ))) =
      P_post * (1 - 1 / D) * ((ε ^ 2 * (1 - ε) ^ 2) / ((1 - ε) * g_max + ε)) *
        ((∑ i ∈ s, (g i - 1) ^ 2) / (s.card : ℝ)) := by
    have hd_ne : (1 - ε) * g_max + ε ≠ 0 := ne_of_gt hdmax_pos
    have hc_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    field_simp [hd_ne, hc_ne]
    left; ring
  linarith

theorem bornAvg_var_upper_bound {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {P_post D ε : ℝ} (hP : 0 < P_post) (hD : 1 < D) (hS : s.Nonempty)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hmean : ∑ i ∈ s, g i = (s.card : ℝ))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    bornAvgPurity P_post D ε s g - flatPurity P_post D ε ≤
      P_post * (1 - 1 / D) * (ε * (1 - ε) ^ 2) * gainVariance s g := by
  rw [bornAvg_exact_boost_identity s g P_post D ε hS hg hmean hε0 hε1]
  unfold gainVariance
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcoeff : 0 < 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  have hpt : ∀ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε) ≤ (g i - 1) ^ 2 / ε := by
    intro i hi
    have hge : ε ≤ (1 - ε) * g i + ε := by
      have : 0 ≤ (1 - ε) * g i := mul_nonneg (by linarith) (hg i hi)
      linarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) hε0 hge
  have hsum_le : (∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) / (s.card : ℝ) ≤
      (∑ i ∈ s, (g i - 1) ^ 2) / (ε * (s.card : ℝ)) := by
    have h1 : ∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε) ≤ ∑ i ∈ s, (g i - 1) ^ 2 / ε :=
      Finset.sum_le_sum hpt
    rw [← Finset.sum_div] at h1
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hcard_pos)
    rwa [div_div] at h2
  have hpref_nn : 0 ≤ P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) := by
    have h1ε : 0 ≤ 1 - ε := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_le hpref_nn
  have heq : P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) * ((∑ i ∈ s, (g i - 1) ^ 2) / (ε * (s.card : ℝ))) =
      P_post * (1 - 1 / D) * (ε * (1 - ε) ^ 2) * ((∑ i ∈ s, (g i - 1) ^ 2) / (s.card : ℝ)) := by
    have hε_ne : ε ≠ 0 := ne_of_gt hε0
    have hc_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    field_simp [hε_ne, hc_ne]
    ring
  linarith

/-- **Theorem A.3f (Universal Upper Bound on Born-Averaged Purification Lift)**:
Regardless of compression ratio `D_P` or distribution sharpness,
`ΔP_Born ≤ P_post · (1 - 1/D) · ε(1-ε) ≤ (1/4) · P_post · (1 - 1/D)`. -/
theorem bornAvg_universal_upper_bound {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {P_post D ε : ℝ} (hP : 0 < P_post) (hD : 1 < D) (hS : s.Nonempty)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hmean : ∑ i ∈ s, g i = (s.card : ℝ))
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    bornAvgPurity P_post D ε s g - flatPurity P_post D ε ≤
      P_post * (1 - 1 / D) * (ε * (1 - ε)) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcoeff : 0 < 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  have hflat : flatPurity P_post D ε = P_post * ((1 / D) + (1 - 1 / D) * (1 - ε) ^ 2) := by
    unfold flatPurity branchPurityTwoStage branchPurityPre
    rw [signalWeight_at_one]
  -- Pointwise: psiKernel ε g ≤ (1 - ε) g
  have hpt : ∀ i ∈ s, psiKernel ε (g i) ≤ (1 - ε) * g i := by
    intro i hi
    unfold psiKernel
    rw [div_le_iff₀ (denom_pos (hg i hi) hε0 hε1)]
    have : (1 - ε) * g i * ((1 - ε) * g i + ε) - (1 - ε) ^ 2 * (g i) ^ 2 = ε * (1 - ε) * g i := by ring
    have hnn : 0 ≤ ε * (1 - ε) * g i := by
      have h1ε : 0 ≤ 1 - ε := by linarith
      have hgi := hg i hi
      positivity
    linarith
  have havg_le : (∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ) ≤ 1 - ε := by
    rw [div_le_iff₀ hcard_pos]
    calc ∑ i ∈ s, psiKernel ε (g i)
        ≤ ∑ i ∈ s, (1 - ε) * g i := Finset.sum_le_sum hpt
      _ = (1 - ε) * ∑ i ∈ s, g i := by rw [← Finset.mul_sum]
      _ = (1 - ε) * (s.card : ℝ) := by rw [hmean]
  rw [hflat]
  unfold bornAvgPurity
  have hpos : 0 ≤ P_post * (1 - 1 / D) := le_of_lt (mul_pos hP hcoeff)
  have hsub : (∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ) - (1 - ε) ^ 2 ≤ ε * (1 - ε) := by
    have hdiff : (1 - ε) - (1 - ε) ^ 2 = ε * (1 - ε) := by ring
    linarith
  calc P_post * (1 / D + (1 - 1 / D) * ((∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ))) -
        P_post * (1 / D + (1 - 1 / D) * (1 - ε) ^ 2)
      = P_post * (1 - 1 / D) * ((∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ) - (1 - ε) ^ 2) := by ring
    _ ≤ P_post * (1 - 1 / D) * (ε * (1 - ε)) := mul_le_mul_of_nonneg_left hsub hpos

/-- **Theorem A.4a (Exact Two-Copy Match-Rate Boost)**:
The probability `∑ p_s²` that two independent copies obtain the same ancilla outcome equals
`(1 + (1 - ε)² Var(g)) / |s|`. -/
theorem two_copy_match_rate_exact {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (ε : ℝ) (hS : s.Nonempty) (hmean : ∑ i ∈ s, g i = (s.card : ℝ)) :
    ∑ i ∈ s, (((1 - ε) * g i + ε) / (s.card : ℝ)) ^ 2 =
      (1 + (1 - ε) ^ 2 * gainVariance s g) / (s.card : ℝ) := by
  unfold gainVariance
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hS.card_pos)
  have hlin : ∑ i ∈ s, (g i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hmean, sub_self]
  have hterm : ∀ i ∈ s, ((1 - ε) * g i + ε) ^ 2 =
      1 + 2 * (1 - ε) * (g i - 1) + (1 - ε) ^ 2 * (g i - 1) ^ 2 := by
    intro i _; ring
  have hsum_sq : ∑ i ∈ s, ((1 - ε) * g i + ε) ^ 2 =
      (s.card : ℝ) + (1 - ε) ^ 2 * ∑ i ∈ s, (g i - 1) ^ 2 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hlin, mul_zero, add_zero,
        ← Finset.mul_sum]
  have h1 : ∑ i ∈ s, (((1 - ε) * g i + ε) / (s.card : ℝ)) ^ 2 =
      (∑ i ∈ s, ((1 - ε) * g i + ε) ^ 2) / (s.card : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => div_pow _ _ 2
  rw [h1, hsum_sq]
  field_simp [hcard_ne]
  left; ring

/-- **Theorem A.4b (Exact Two-Copy Matched-Branch Closed-Form Purity Law)**:
When weighted by matched-branch probability `p_s²`, the aggregate purity depends **exclusively**
on the gain variance `V = Var(g)` via `W_match²(ε, V) = (1-ε)²(1+V) / ((1-ε)²(1+V) + ε(2-ε))`,
with no dependence on higher moments. -/
theorem two_copy_matched_purity_exact {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {P_post D ε : ℝ} (hS : s.Nonempty) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hmean : ∑ i ∈ s, g i = (s.card : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∑ i ∈ s, (((1 - ε) * g i + ε) / (s.card : ℝ)) ^ 2 * branchPurityTwoStage P_post D (g i) ε) /
      (∑ i ∈ s, (((1 - ε) * g i + ε) / (s.card : ℝ)) ^ 2) =
      P_post * ((1 / D) + (1 - 1 / D) * matchedPurityWeight ε (gainVariance s g)) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hden := two_copy_match_rate_exact s g ε hS hmean
  have hvar_nn : 0 ≤ gainVariance s g :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (le_of_lt hcard_pos)
  have hden_pos : 0 < (1 + (1 - ε) ^ 2 * gainVariance s g) / (s.card : ℝ) := by
    have : 0 ≤ (1 - ε) ^ 2 * gainVariance s g := mul_nonneg (sq_nonneg _) hvar_nn
    exact div_pos (by linarith) hcard_pos
  -- Cancellation of denominator inside p_i² · w(g_i)² = ((1-ε)g_i / |s|)²
  set invD := (1 : ℝ) / D
  have hnum_term : ∀ i ∈ s,
      (((1 - ε) * g i + ε) / (s.card : ℝ)) ^ 2 * branchPurityTwoStage P_post D (g i) ε =
        P_post * (invD * (((1 - ε) * g i + ε) / (s.card : ℝ)) ^ 2 +
          (1 - invD) * (((1 - ε) * g i) / (s.card : ℝ)) ^ 2) := by
    intro i hi
    unfold branchPurityTwoStage branchPurityPre signalWeight
    change (((1 - ε) * g i + ε) / (s.card : ℝ)) ^ 2 *
        (P_post * (invD + (1 - invD) * (((1 - ε) * g i) / ((1 - ε) * g i + ε)) ^ 2)) =
      P_post * (invD * (((1 - ε) * g i + ε) / (s.card : ℝ)) ^ 2 +
        (1 - invD) * (((1 - ε) * g i) / (s.card : ℝ)) ^ 2)
    have hd : (1 - ε) * g i + ε ≠ 0 := ne_of_gt (denom_pos (hg i hi) hε0 hε1)
    field_simp [hd, hcard_ne]
    ring
  rw [Finset.sum_congr rfl hnum_term, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  -- Evaluate ∑ ((1-ε) g_i / |s|)² = (1-ε)² (1 + V) / |s|
  have hg2_sum : ∑ i ∈ s, (g i) ^ 2 = (s.card : ℝ) * (1 + gainVariance s g) := by
    unfold gainVariance
    have hsq : ∑ i ∈ s, (g i - 1) ^ 2 = (∑ i ∈ s, (g i) ^ 2) - 2 * (∑ i ∈ s, g i) + (s.card : ℝ) := by
      have hpt : ∀ i ∈ s, (g i - 1) ^ 2 = (g i) ^ 2 - 2 * g i + 1 := fun i _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hmean] at hsq
    field_simp [hcard_ne]
    linarith
  have hsig_sum : ∑ i ∈ s, (((1 - ε) * g i) / (s.card : ℝ)) ^ 2 =
      ((1 - ε) ^ 2 * (1 + gainVariance s g)) / (s.card : ℝ) := by
    have h1 : ∀ i ∈ s, (((1 - ε) * g i) / (s.card : ℝ)) ^ 2 =
        ((1 - ε) ^ 2 / (s.card : ℝ) ^ 2) * (g i) ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hg2_sum]
    field_simp [hcard_ne]
    ring
  rw [hsig_sum, hden]
  unfold matchedPurityWeight
  have hV_den : (1 - ε) ^ 2 * (1 + gainVariance s g) + ε * (2 - ε) =
      1 + (1 - ε) ^ 2 * gainVariance s g := by ring
  rw [hV_den]
  have h1V_ne : 1 + (1 - ε) ^ 2 * gainVariance s g ≠ 0 := by
    have : 0 ≤ (1 - ε) ^ 2 * gainVariance s g := mul_nonneg (sq_nonneg _) hvar_nn
    linarith
  change P_post * (invD * ((1 + (1 - ε) ^ 2 * gainVariance s g) / (s.card : ℝ)) +
      (1 - invD) * ((1 - ε) ^ 2 * (1 + gainVariance s g) / (s.card : ℝ))) /
      ((1 + (1 - ε) ^ 2 * gainVariance s g) / (s.card : ℝ)) =
    P_post * (invD + (1 - invD) * ((1 - ε) ^ 2 * (1 + gainVariance s g) / (1 + (1 - ε) ^ 2 * gainVariance s g)))
  field_simp [hcard_ne, h1V_ne]

/-- **Theorem A.4c (Exact First-Order Matched Boost Formula & Strict Monotonicity in Variance `V`)**:
`W_match²(ε, V) - (1-ε)² = ε(2-ε)(1-ε)² V / ((1-ε)²(1+V) + ε(2-ε))`, strictly positive iff `V > 0`. -/
theorem two_copy_matched_boost_exact {ε V : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hV : 0 ≤ V) :
    matchedPurityWeight ε V - (1 - ε) ^ 2 =
      (ε * (2 - ε) * (1 - ε) ^ 2 * V) / ((1 - ε) ^ 2 * (1 + V) + ε * (2 - ε)) := by
  unfold matchedPurityWeight
  have hd : 0 < (1 - ε) ^ 2 * (1 + V) + ε * (2 - ε) := by
    have h1 : 0 < (1 - ε) ^ 2 * (1 + V) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    have h2 : 0 < ε * (2 - ε) := mul_pos hε0 (by linarith)
    linarith
  have hd_ne : (1 - ε) ^ 2 * (1 + V) + ε * (2 - ε) ≠ 0 := ne_of_gt hd
  field_simp [hd_ne]
  ring

theorem matchedPurityWeight_strictMono {ε V₁ V₂ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hV₁ : 0 ≤ V₁) (hlt : V₁ < V₂) :
    matchedPurityWeight ε V₁ < matchedPurityWeight ε V₂ := by
  unfold matchedPurityWeight
  have hd1 : 0 < (1 - ε) ^ 2 * (1 + V₁) + ε * (2 - ε) := by
    have h1 : 0 < (1 - ε) ^ 2 * (1 + V₁) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    have h2 : 0 < ε * (2 - ε) := mul_pos hε0 (by linarith)
    linarith
  have hd2 : 0 < (1 - ε) ^ 2 * (1 + V₂) + ε * (2 - ε) := by
    have h1 : 0 < (1 - ε) ^ 2 * (1 + V₂) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    have h2 : 0 < ε * (2 - ε) := mul_pos hε0 (by linarith)
    linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff :
      ((1 - ε) ^ 2 * (1 + V₂)) * ((1 - ε) ^ 2 * (1 + V₁) + ε * (2 - ε)) -
      ((1 - ε) ^ 2 * (1 + V₁)) * ((1 - ε) ^ 2 * (1 + V₂) + ε * (2 - ε)) =
      (1 - ε) ^ 2 * ε * (2 - ε) * (V₂ - V₁) := by ring
  have hpos : 0 < (1 - ε) ^ 2 * ε * (2 - ε) * (V₂ - V₁) := by
    have h1 : 0 < 1 - ε := by linarith
    have h2 : 0 < 2 - ε := by linarith
    have h3 : 0 < V₂ - V₁ := by linarith
    positivity
  linarith

/-- **Theorem A.3g (Exact Conservation of Born-Averaged Linear Signal Weight)**:
Under global pre-projection depolarizing noise `ε`, the Born-averaged linear signal weight
`∑ p_obs(s) · w(g_s, ε)` is strictly conserved at `1 - ε` regardless of gain fluctuations.
Hence fluctuation-induced purification does not alter average linear fidelity, but redistributes
fidelity across branches to boost the nonlinear conditional purity. -/
theorem bornAvg_signalWeight_conserved {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {ε : ℝ} (hS : s.Nonempty) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hmean : ∑ i ∈ s, g i = (s.card : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∑ i ∈ s, (((1 - ε) * g i + ε) / (s.card : ℝ)) * signalWeight (g i) ε) = 1 - ε := by
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hS.card_pos)
  have hpt : ∀ i ∈ s, (((1 - ε) * g i + ε) / (s.card : ℝ)) * signalWeight (g i) ε =
      ((1 - ε) / (s.card : ℝ)) * g i := by
    intro i hi
    unfold signalWeight
    have hd : (1 - ε) * g i + ε ≠ 0 := ne_of_gt (denom_pos (hg i hi) hε0 hε1)
    field_simp [hd, hcard_ne]
    ring
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hmean]
  field_simp [hcard_ne]

/-- **Theorem A.3h (Fluctuation–Purification Variance Identity)**:
Because `E_Born[w(g)] = 1 - ε` is strictly conserved, the single-copy Born-averaged
purification lift boost equals the exact Born variance `Var_Born(w(g))` of the conditional
signal weight `w(g_s, ε)`. -/
theorem bornAvg_boost_eq_signalWeight_var {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {P_post D ε : ℝ} (hS : s.Nonempty) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hmean : ∑ i ∈ s, g i = (s.card : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    bornAvgPurity P_post D ε s g - flatPurity P_post D ε =
      P_post * (1 - 1 / D) *
        (∑ i ∈ s, (((1 - ε) * g i + ε) / (s.card : ℝ)) * (signalWeight (g i) ε - (1 - ε)) ^ 2) := by
  rw [bornAvg_exact_boost_identity s g P_post D ε hS hg hmean hε0 hε1]
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hS.card_pos)
  have hpt : ∀ i ∈ s,
      (((1 - ε) * g i + ε) / (s.card : ℝ)) * (signalWeight (g i) ε - (1 - ε)) ^ 2 =
        ((ε ^ 2 * (1 - ε) ^ 2) / (s.card : ℝ)) * ((g i - 1) ^ 2 / ((1 - ε) * g i + ε)) := by
    intro i hi
    unfold signalWeight
    have hd : (1 - ε) * g i + ε ≠ 0 := ne_of_gt (denom_pos (hg i hi) hε0 hε1)
    field_simp [hd, hcard_ne]
    ring
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  ring

/-- **Theorem A.4d (Exact Squared-Born vs. Born Covariance Identity)**:
For any normalized branch probabilities `p` (`∑ p_i = 1`, `∑ p_i² > 0`) and arbitrary branch
purities `q`, the difference between squared-Born (two-copy matched) and Born-averaged purity
equals the exact probability-purity covariance divided by `∑ p_i²`, written symmetrically as
`((1/2) ∑_i ∑_j p_i p_j (p_i - p_j)(q_i - q_j)) / ∑ p_i²`. This unifies negative (monitored
maximally-mixed), zero (data-only noise), and positive (pre-projection joint noise) regimes. -/
theorem two_copy_minus_born_covariance_identity {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp_sum : ∑ i ∈ s, p i = 1) (hp2_pos : 0 < ∑ i ∈ s, (p i) ^ 2) :
    (∑ i ∈ s, (p i) ^ 2 * q i) / (∑ i ∈ s, (p i) ^ 2) - ∑ i ∈ s, p i * q i =
      ((1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j)) /
        (∑ i ∈ s, (p i) ^ 2) := by
  have hden_ne : ∑ i ∈ s, (p i) ^ 2 ≠ 0 := ne_of_gt hp2_pos
  have hdbl :
      ∑ i ∈ s, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j) =
        2 * ((∑ i ∈ s, (p i) ^ 2 * q i) * (∑ j ∈ s, p j) -
             (∑ i ∈ s, (p i) ^ 2) * (∑ j ∈ s, p j * q j)) := by
    have hinner : ∀ i ∈ s,
        ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j) =
          (p i ^ 2 * q i) * (∑ j ∈ s, p j) -
          (p i ^ 2) * (∑ j ∈ s, p j * q j) -
          (p i * q i) * (∑ j ∈ s, p j ^ 2) +
          p i * (∑ j ∈ s, p j ^ 2 * q j) := by
      intro i _
      have hpt : ∀ j ∈ s, p i * p j * (p i - p j) * (q i - q j) =
          (p i ^ 2 * q i) * p j - (p i ^ 2) * (p j * q j) -
          (p i * q i) * (p j ^ 2) + p i * (p j ^ 2 * q j) := fun j _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [hdbl, hp_sum]
  field_simp [hden_ne]

/-- **Corollary A.4e (Zero-Response Regime under Data-Only Depolarizing Noise)**:
When noise acts exclusively on the physical output register (`E_A ⊗ I_P`), conditional purity
`q_i ≡ c` is independent of branch gain `g_i`, yielding identically zero two-copy response even
for arbitrarily large gain variance `V > 0`. -/
theorem two_copy_data_only_noise_zero_response {ι : Type*} (s : Finset ι) (p q : ι → ℝ) (c : ℝ)
    (hp_sum : ∑ i ∈ s, p i = 1) (hp2_pos : 0 < ∑ i ∈ s, (p i) ^ 2)
    (hq_const : ∀ i ∈ s, q i = c) :
    (∑ i ∈ s, (p i) ^ 2 * q i) / (∑ i ∈ s, (p i) ^ 2) - ∑ i ∈ s, p i * q i = 0 := by
  rw [two_copy_minus_born_covariance_identity s p q hp_sum hp2_pos]
  have hzero : ∑ i ∈ s, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [hq_const i hi, hq_const j hj, sub_self, mul_zero]
  rw [hzero, mul_zero, zero_div]

/-- **Corollary A.4f (Negative-Response Regime under Anti-Monotone Probability–Purity Correlation)**:
Whenever purer branches carry lower Born probability (`(p_i - p_j)(q_i - q_j) ≤ 0` with strict
inequality on at least one active pair, as observed in monitored-circuit regimes), squared-Born
two-copy reweighting strictly suppresses average purity below Born averaging. -/
theorem two_copy_antimonotone_suppresses {ι : Type*} [DecidableEq ι] (s : Finset ι) (p q : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1) (hp2_pos : 0 < ∑ i ∈ s, (p i) ^ 2)
    (hanti : ∀ i ∈ s, ∀ j ∈ s, (p i - p j) * (q i - q j) ≤ 0)
    (hstrict : ∃ i ∈ s, ∃ j ∈ s, 0 < p i * p j ∧ (p i - p j) * (q i - q j) < 0) :
    (∑ i ∈ s, (p i) ^ 2 * q i) / (∑ i ∈ s, (p i) ^ 2) < ∑ i ∈ s, p i * q i := by
  have hid := two_copy_minus_born_covariance_identity s p q hp_sum hp2_pos
  rcases hstrict with ⟨i₀, hi₀, j₀, hj₀, hpij_pos, hneg⟩
  have hterm_le : ∀ i ∈ s, ∀ j ∈ s, p i * p j * (p i - p j) * (q i - q j) ≤ 0 := by
    intro i hi j hj
    have hpp : 0 ≤ p i * p j := mul_nonneg (hp_nn i hi) (hp_nn j hj)
    have hmul : p i * p j * ((p i - p j) * (q i - q j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpp (hanti i hi j hj)
    linarith
  have hrow_le : ∀ i ∈ s, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j) ≤ 0 :=
    fun i hi => Finset.sum_nonpos (fun j hj => hterm_le i hi j hj)
  have hi₀_lt : ∑ j ∈ s, p i₀ * p j * (p i₀ - p j) * (q i₀ - q j) < 0 := by
    rw [← Finset.add_sum_erase _ _ hj₀]
    have h1 : p i₀ * p j₀ * (p i₀ - p j₀) * (q i₀ - q j₀) < 0 := by
      have : p i₀ * p j₀ * ((p i₀ - p j₀) * (q i₀ - q j₀)) < 0 :=
        mul_neg_of_pos_of_neg hpij_pos hneg
      linarith
    have h2 : ∑ j ∈ s.erase j₀, p i₀ * p j * (p i₀ - p j) * (q i₀ - q j) ≤ 0 :=
      Finset.sum_nonpos (fun j hj => hterm_le i₀ hi₀ j (Finset.mem_of_mem_erase hj))
    linarith
  have hsum_lt : ∑ i ∈ s, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j) < 0 := by
    rw [← Finset.add_sum_erase _ _ hi₀]
    have hrest : ∑ i ∈ s.erase i₀, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j) ≤ 0 :=
      Finset.sum_nonpos (fun i hi => hrow_le i (Finset.mem_of_mem_erase hi))
    linarith
  have hdiv_lt : ((1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j)) /
      (∑ i ∈ s, (p i) ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hp2_pos
  linarith

/-- **Theorem A.4g (Unconditional Strict Two-Copy Dominance over Single-Copy Born Averaging)**:
Under global pre-projection depolarizing noise `ε ∈ (0, 1)`, for every non-negative gain
distribution with unit mean and positive variance `V > 0` (without a lower bound on
`g_min` or an auxiliary regime inequality), two-copy matched purity strictly exceeds
single-copy Born-averaged purity: `P_Born < P_match`. -/
theorem two_copy_strictly_dominates_born_unconditional {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ) {P_post D ε : ℝ}
    (hP : 0 < P_post) (hD : 1 < D) (hS : s.Nonempty)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hmean : ∑ i ∈ s, g i = (s.card : ℝ))
    (hε0 : 0 < ε) (hε1 : ε < 1) (hV_pos : 0 < gainVariance s g) :
    bornAvgPurity P_post D ε s g <
      P_post * (1 / D + (1 - 1 / D) * matchedPurityWeight ε (gainVariance s g)) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  set p : ι → ℝ := fun i => ((1 - ε) * g i + ε) / (s.card : ℝ)
  set q : ι → ℝ := fun i => (signalWeight (g i) ε) ^ 2
  have hp_pos : ∀ i ∈ s, 0 < p i :=
    fun i hi => div_pos (denom_pos (hg i hi) hε0 hε1) hcard_pos
  have hp_sum : ∑ i ∈ s, p i = 1 := by
    have h1 : ∑ i ∈ s, ((1 - ε) * g i + ε) = (s.card : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmean, Finset.sum_const, nsmul_eq_mul]
      ring
    simp only [p]
    rw [← Finset.sum_div, h1, div_self hcard_ne]
  have hp2_eq : ∑ i ∈ s, (p i) ^ 2 = (1 + (1 - ε) ^ 2 * gainVariance s g) / (s.card : ℝ) :=
    two_copy_match_rate_exact s g ε hS hmean
  have hp2_pos : 0 < ∑ i ∈ s, (p i) ^ 2 := by
    rw [hp2_eq]
    have : 0 ≤ (1 - ε) ^ 2 * gainVariance s g := mul_nonneg (sq_nonneg _) (le_of_lt hV_pos)
    exact div_pos (by linarith) hcard_pos
  have hpq_eq : ∑ i ∈ s, p i * q i = (∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ) := by
    have hpt : ∀ i ∈ s, p i * q i = psiKernel ε (g i) / (s.card : ℝ) := by
      intro i hi
      simp only [p, q]
      unfold signalWeight psiKernel
      have hd : (1 - ε) * g i + ε ≠ 0 := ne_of_gt (denom_pos (hg i hi) hε0 hε1)
      field_simp [hd, hcard_ne]
      ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
  have hp2q_eq : (∑ i ∈ s, (p i) ^ 2 * q i) / (∑ i ∈ s, (p i) ^ 2) =
      matchedPurityWeight ε (gainVariance s g) := by
    have hpt : ∀ i ∈ s, (p i) ^ 2 * q i = ((1 - ε) ^ 2 / (s.card : ℝ) ^ 2) * (g i) ^ 2 := by
      intro i hi
      simp only [p, q]
      unfold signalWeight
      have hd : (1 - ε) * g i + ε ≠ 0 := ne_of_gt (denom_pos (hg i hi) hε0 hε1)
      field_simp [hd, hcard_ne]
      ring
    have hg2_sum : ∑ i ∈ s, (g i) ^ 2 = (s.card : ℝ) * (1 + gainVariance s g) := by
      unfold gainVariance
      have hsq : ∑ i ∈ s, (g i - 1) ^ 2 = (∑ i ∈ s, (g i) ^ 2) - 2 * (∑ i ∈ s, g i) + (s.card : ℝ) := by
        have h1 : ∀ i ∈ s, (g i - 1) ^ 2 = (g i) ^ 2 - 2 * g i + 1 := fun i _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hmean] at hsq
      field_simp [hcard_ne]
      linarith
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hg2_sum, hp2_eq]
    unfold matchedPurityWeight
    have hV_den : (1 - ε) ^ 2 * (1 + gainVariance s g) + ε * (2 - ε) =
        1 + (1 - ε) ^ 2 * gainVariance s g := by ring
    rw [hV_den]
    have h1V_ne : 1 + (1 - ε) ^ 2 * gainVariance s g ≠ 0 := by
      have : 0 ≤ (1 - ε) ^ 2 * gainVariance s g := mul_nonneg (sq_nonneg _) (le_of_lt hV_pos)
      linarith
    field_simp [hcard_ne, h1V_ne]
    ring
  have hid := two_copy_minus_born_covariance_identity s p q hp_sum hp2_pos
  rw [hp2q_eq, hpq_eq] at hid
  -- Monotonicity of p and q in g ≥ 0
  have hmono_pair : ∀ i ∈ s, ∀ j ∈ s, g i < g j → 0 < (p i - p j) * (q i - q j) := by
    intro i hi j hj hlt
    have h1ε : 0 < 1 - ε := by linarith
    have hp_lt : p i < p j := by
      simp only [p]
      exact div_lt_div_of_pos_right (by nlinarith) hcard_pos
    have hw_lt : signalWeight (g i) ε < signalWeight (g j) ε :=
      signalWeight_strictMono (hg i hi) hlt hε0 hε1
    have hw_nn : 0 ≤ signalWeight (g i) ε := by
      unfold signalWeight
      exact div_nonneg (mul_nonneg (le_of_lt h1ε) (hg i hi)) (le_of_lt (denom_pos (hg i hi) hε0 hε1))
    have hq_lt : q i < q j := by
      simp only [q]
      nlinarith
    nlinarith
  have hterm_nn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ p i * p j * (p i - p j) * (q i - q j) := by
    intro i hi j hj
    have hpp : 0 < p i * p j := mul_pos (hp_pos i hi) (hp_pos j hj)
    rcases lt_trichotomy (g i) (g j) with hlt | heq | hgt
    · have h1 := hmono_pair i hi j hj hlt
      nlinarith
    · have hp_eq : p i = p j := by simp only [p, heq]
      rw [hp_eq, sub_self, mul_zero, zero_mul]
    · have h1 := hmono_pair j hj i hi hgt
      have hprod : p i * p j * (p i - p j) * (q i - q j) =
          (p i * p j) * ((p j - p i) * (q j - q i)) := by ring
      nlinarith
  -- Existence of distinct gains since V > 0
  have hex : ∃ i ∈ s, ∃ j ∈ s, g i < g j := by
    by_contra hnone
    simp only [not_exists, not_and, not_lt] at hnone
    rcases hS with ⟨i₀, hi₀⟩
    have hconst : ∀ i ∈ s, g i = g i₀ := fun i hi => le_antisymm (hnone i₀ hi₀ i hi) (hnone i hi i₀ hi₀)
    have hg0 : g i₀ = 1 := by
      have hsum_c : ∑ i ∈ s, g i = (s.card : ℝ) * g i₀ := by
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_c] at hmean
      exact mul_left_cancel₀ hcard_ne (by linarith)
    have hV0 : gainVariance s g = 0 := by
      unfold gainVariance
      have h0 : ∑ i ∈ s, (g i - 1) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hconst i hi, hg0]; ring
      rw [h0, zero_div]
    linarith
  rcases hex with ⟨i₀, hi₀, j₀, hj₀, hlt⟩
  have hi₀_pos : 0 < ∑ j ∈ s, p i₀ * p j * (p i₀ - p j) * (q i₀ - q j) := by
    rw [← Finset.add_sum_erase _ _ hj₀]
    have h1 : 0 < p i₀ * p j₀ * (p i₀ - p j₀) * (q i₀ - q j₀) := by
      have hpp : 0 < p i₀ * p j₀ := mul_pos (hp_pos i₀ hi₀) (hp_pos j₀ hj₀)
      have hmq : 0 < (p i₀ - p j₀) * (q i₀ - q j₀) := hmono_pair i₀ hi₀ j₀ hj₀ hlt
      nlinarith
    have h2 : 0 ≤ ∑ j ∈ s.erase j₀, p i₀ * p j * (p i₀ - p j) * (q i₀ - q j) :=
      Finset.sum_nonneg fun j hj => hterm_nn i₀ hi₀ j (Finset.mem_of_mem_erase hj)
    linarith
  have hsum_pos : 0 < ∑ i ∈ s, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j) := by
    rw [← Finset.add_sum_erase _ _ hi₀]
    have hrest : 0 ≤ ∑ i ∈ s.erase i₀, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j) :=
      Finset.sum_nonneg fun i hi =>
        Finset.sum_nonneg fun j hj => hterm_nn i (Finset.mem_of_mem_erase hi) j hj
    linarith
  have hgap : (∑ i ∈ s, psiKernel ε (g i)) / (s.card : ℝ) <
      matchedPurityWeight ε (gainVariance s g) := by
    have hpos_div : 0 < ((1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, p i * p j * (p i - p j) * (q i - q j)) /
        (∑ i ∈ s, (p i) ^ 2) := div_pos (by linarith) hp2_pos
    linarith
  have hcoeff : 0 < P_post * (1 - 1 / D) := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    exact mul_pos hP (by linarith)
  unfold bornAvgPurity
  nlinarith

/-- **Theorem A.7 (Equal-Variance Two-Copy Invariance & Exact Skewness Separation Witness)**:
Two gain distributions with identical variance `V` share identical two-copy match rates and
matched purity weights, eliminating all higher moments (`3rd`, `4th`, ...). By contrast,
single-copy Born-averaged purity strictly distinguishes higher moments: at `D_P = 4, V = 1`,
`g_A = (0, 0, 2, 2)` and `g_B = (1 + √3, 1 - 1/√3, 1 - 1/√3, 1 - 1/√3)` share exact `V = 1`
and identical two-copy observables yet satisfy `P_Born(g_A) > P_Born(g_B)` for all `ε ∈ (0, 1)`. -/
theorem iso_variance_two_copy_invariance {ι : Type*} (s : Finset ι) (g₁ g₂ : ι → ℝ) {ε : ℝ}
    (hS : s.Nonempty) (hmean₁ : ∑ i ∈ s, g₁ i = (s.card : ℝ))
    (hmean₂ : ∑ i ∈ s, g₂ i = (s.card : ℝ))
    (hV_eq : gainVariance s g₁ = gainVariance s g₂) :
    (∑ i ∈ s, (((1 - ε) * g₁ i + ε) / (s.card : ℝ)) ^ 2 =
      ∑ i ∈ s, (((1 - ε) * g₂ i + ε) / (s.card : ℝ)) ^ 2) ∧
    (matchedPurityWeight ε (gainVariance s g₁) = matchedPurityWeight ε (gainVariance s g₂)) := by
  rw [two_copy_match_rate_exact s g₁ ε hS hmean₁, two_copy_match_rate_exact s g₂ ε hS hmean₂, hV_eq]
  exact ⟨rfl, rfl⟩

theorem iso_variance_born_separation_witness {P_post D ε : ℝ}
    (hP : 0 < P_post) (hD : 1 < D) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let gA : Fin 4 → ℝ := fun i => if i.val < 2 then 0 else 2
    let r : ℝ := Real.sqrt 3
    let gB : Fin 4 → ℝ := fun i => if i = 0 then 1 + r else 1 - 1 / r
    gainVariance Finset.univ gA = 1 ∧
    gainVariance Finset.univ gB = 1 ∧
    bornAvgPurity P_post D ε Finset.univ gB < bornAvgPurity P_post D ε Finset.univ gA := by
  intro gA r gB
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_ge1 : 1 ≤ r := by
    have : (1 : ℝ) = Real.sqrt 1 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt (by norm_num)
  have hmeanA : ∑ i : Fin 4, gA i = ((Finset.univ : Finset (Fin 4)).card : ℝ) := by
    simp [gA, Fin.sum_univ_four, show (3 : Fin 4).val = 3 from rfl]; norm_num
  have hmeanB : ∑ i : Fin 4, gB i = ((Finset.univ : Finset (Fin 4)).card : ℝ) := by
    rw [Fin.sum_univ_four]
    simp only [gB, Fin.isValue, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero,
      ite_false, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    have h2 : (2 : Fin 4) ≠ 0 := by decide
    have h3 : (3 : Fin 4) ≠ 0 := by decide
    simp only [h2, h3, ite_false]
    field_simp [hr_ne]
    nlinarith [hr_sq]
  have hVA : gainVariance Finset.univ gA = 1 := by
    unfold gainVariance
    simp [gA, Fin.sum_univ_four, show (3 : Fin 4).val = 3 from rfl]; norm_num
  have hVB : gainVariance Finset.univ gB = 1 := by
    unfold gainVariance
    rw [Fin.sum_univ_four]
    have h1 : (1 : Fin 4) ≠ 0 := by decide
    have h2 : (2 : Fin 4) ≠ 0 := by decide
    have h3 : (3 : Fin 4) ≠ 0 := by decide
    simp only [gB, ite_true, h1, h2, h3, ite_false, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    field_simp [hr_ne]
    nlinarith [hr_sq]
  have hgA_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ gA i := by
    intro i _; simp only [gA]; split_ifs <;> norm_num
  have hgB_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ gB i := by
    intro i _
    have hinv : 1 / r ≤ 1 := (div_le_one hr_pos).mpr hr_ge1
    simp only [gB]; split_ifs <;> linarith
  refine ⟨hVA, hVB, ?_⟩
  have hboostA := bornAvg_exact_boost_identity Finset.univ gA P_post D ε Finset.univ_nonempty hgA_nn hmeanA hε0 hε1
  have hboostB := bornAvg_exact_boost_identity Finset.univ gB P_post D ε Finset.univ_nonempty hgB_nn hmeanB hε0 hε1
  have ht0 : 0 < 1 - ε := by linarith
  have h1mt2 : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
  have hsumA : ∑ i : Fin 4, (gA i - 1) ^ 2 / ((1 - ε) * gA i + ε) = 4 / (1 - (1 - ε) ^ 2) := by
    rw [Fin.sum_univ_four]
    simp only [gA, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
    have hd2 : (0 : ℝ) < 2 - ε := by linarith
    have heq : 1 - (1 - ε) ^ 2 = ε * (2 - ε) := by ring
    rw [heq]
    have h2e : (1 - ε) * 2 + ε = 2 - ε := by ring
    rw [h2e]
    field_simp [ne_of_gt hε0, ne_of_gt hd2]
    ring
  have hsumB : ∑ i : Fin 4, (gB i - 1) ^ 2 / ((1 - ε) * gB i + ε) =
      (4 * r) / (r * (1 - (1 - ε) ^ 2) + 2 * (1 - ε)) := by
    rw [Fin.sum_univ_four]
    have h1 : (1 : Fin 4) ≠ 0 := by decide
    have h2 : (2 : Fin 4) ≠ 0 := by decide
    have h3 : (3 : Fin 4) ≠ 0 := by decide
    simp only [gB, ite_true, h1, h2, h3, ite_false]
    have hpos1 : 0 < 1 + (1 - ε) * r := by positivity
    have hpos2 : 0 < r - (1 - ε) := by linarith
    have hpos3 : 0 < r * (1 - (1 - ε) ^ 2) + 2 * (1 - ε) := by positivity
    have ht0_eq : (1 + r - 1) ^ 2 / ((1 - ε) * (1 + r) + ε) = 3 / (1 + (1 - ε) * r) := by
      have h1 : (1 + r - 1) ^ 2 = 3 := by rw [add_sub_cancel_left]; exact hr_sq
      have h2 : (1 - ε) * (1 + r) + ε = 1 + (1 - ε) * r := by ring
      rw [h1, h2]
    have ht1_eq : (1 - 1 / r - 1) ^ 2 / ((1 - ε) * (1 - 1 / r) + ε) =
        (1 / 3 : ℝ) * (r / (r - (1 - ε))) := by
      have hden1 : (1 - ε) * (1 - 1 / r) + ε = (r - (1 - ε)) / r := by
        field_simp [hr_ne]; ring
      have hnum1 : (1 - 1 / r - 1) ^ 2 = 1 / 3 := by
        have : (1 - 1 / r - 1) ^ 2 = 1 / r ^ 2 := by field_simp [hr_ne]
        rw [this, hr_sq]
      rw [hnum1, hden1]
      field_simp [ne_of_gt hpos2, hr_ne]
    rw [ht0_eq, ht1_eq]
    have hcombine : 3 / (1 + (1 - ε) * r) + (1 / 3) * (r / (r - (1 - ε))) +
        (1 / 3) * (r / (r - (1 - ε))) + (1 / 3) * (r / (r - (1 - ε))) =
        3 / (1 + (1 - ε) * r) + r / (r - (1 - ε)) := by ring
    rw [hcombine]
    have hprod_den : (1 + (1 - ε) * r) * (r - (1 - ε)) = r * (1 - (1 - ε) ^ 2) + 2 * (1 - ε) := by
      have : (1 + (1 - ε) * r) * (r - (1 - ε)) = r * (1 - (1 - ε) ^ 2) + (r ^ 2 - 1) * (1 - ε) := by ring
      rw [this, hr_sq]; ring
    have hprod_num : 3 * (r - (1 - ε)) + (1 + (1 - ε) * r) * r = 4 * r := by
      have : 3 * (r - (1 - ε)) + (1 + (1 - ε) * r) * r = 4 * r + (r ^ 2 - 3) * (1 - ε) := by ring
      rw [this, hr_sq]; ring
    rw [div_add_div _ _ (ne_of_gt hpos1) (ne_of_gt hpos2), hprod_num, hprod_den]
  have hsum_lt : ∑ i : Fin 4, (gB i - 1) ^ 2 / ((1 - ε) * gB i + ε) <
      ∑ i : Fin 4, (gA i - 1) ^ 2 / ((1 - ε) * gA i + ε) := by
    rw [hsumA, hsumB]
    have hpos3 : 0 < r * (1 - (1 - ε) ^ 2) + 2 * (1 - ε) := by positivity
    rw [div_lt_div_iff₀ hpos3 h1mt2]
    have hgap : 4 * (r * (1 - (1 - ε) ^ 2) + 2 * (1 - ε)) - 4 * r * (1 - (1 - ε) ^ 2) =
        8 * (1 - ε) := by ring
    linarith [ht0]
  have hcoeff : 0 < P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) := by
    have h1 : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    have h1' : 0 < 1 - 1 / D := by linarith
    positivity
  have hcard4 : (0 : ℝ) < ((Finset.univ : Finset (Fin 4)).card : ℝ) := by norm_num
  have hdiv_lt : (∑ i : Fin 4, (gB i - 1) ^ 2 / ((1 - ε) * gB i + ε)) /
      ((Finset.univ : Finset (Fin 4)).card : ℝ) <
      (∑ i : Fin 4, (gA i - 1) ^ 2 / ((1 - ε) * gA i + ε)) /
      ((Finset.univ : Finset (Fin 4)).card : ℝ) := div_lt_div_of_pos_right hsum_lt hcard4
  have hmul_lt := mul_lt_mul_of_pos_left hdiv_lt hcoeff
  linarith [hboostA, hboostB, hmul_lt]

/-- **Proposition A.8 (Twin-Copy SWAP Mismatch One-Sided Bound)**:
Representing two conditional density matrices `ρ₁, ρ₂` in any orthonormal Hermitian basis by real
coordinate vectors `x, y`, the twin-copy SWAP observable `Tr(ρ₁ ρ₂) = ∑ x_i y_i` equals the
average single-copy purity minus half the squared Hilbert-Schmidt copy mismatch
`‖ρ₁ - ρ₂‖₂² / 2`, and therefore never exceeds average single-copy purity. -/
theorem twin_copy_swap_mismatch_bound {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, x i * y i =
      (∑ i ∈ s, (x i) ^ 2 + ∑ i ∈ s, (y i) ^ 2) / 2 - (∑ i ∈ s, (x i - y i) ^ 2) / 2) ∧
    (∑ i ∈ s, x i * y i ≤ (∑ i ∈ s, (x i) ^ 2 + ∑ i ∈ s, (y i) ^ 2) / 2) := by
  have hid : ∑ i ∈ s, x i * y i =
      (∑ i ∈ s, (x i) ^ 2 + ∑ i ∈ s, (y i) ^ 2) / 2 - (∑ i ∈ s, (x i - y i) ^ 2) / 2 := by
    have hpt : ∀ i ∈ s, x i * y i = ((x i) ^ 2 + (y i) ^ 2) / 2 - (x i - y i) ^ 2 / 2 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
        Finset.sum_add_distrib]
  refine ⟨hid, ?_⟩
  have hsq_nn : 0 ≤ ∑ i ∈ s, (x i - y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- **Corollary A.5 (Single-State Negative, Zero, and Positive Noise-Location Switch Witness)**:
On the single 4-qubit pure state `|Ψ⟩ = √(1/3)|00⟩_A|00⟩_P + √(2/9)|11⟩_A(|01⟩_P + |10⟩_P + |11⟩_P)`
(`D_A = D_P = 4`) at fixed depolarizing strength `ε = 1/3`, changing only the physical register
subjected to depolarization realizes all three two-copy response signs:
  - Data-only (`E_A ⊗ I_P`): `D_Data = 0`;
  - Joint (`E_AP`): `D_Joint = +376 / 67925 > 0`;
  - Ancilla-only (`I_A ⊗ E_P`): shares the same ancilla marginal `p'` as Joint, yet
    reverses the response to strictly negative `D_Ancilla = -1088 / 203775 < 0`. -/
theorem same_state_three_sign_location_witness :
    let p_data : Fin 4 → ℝ := fun i => if i = 0 then (1 : ℝ) / 3 else 2 / 9
    let q_data : Fin 4 → ℝ := fun _ => (7 : ℝ) / 12
    let p_ja : Fin 4 → ℝ := fun i => if i = 0 then (11 : ℝ) / 36 else 25 / 108
    let q_joint : Fin 4 → ℝ := fun i => if i = 0 then (313 : ℝ) / 484 else 1393 / 2500
    let q_anc : Fin 4 → ℝ := fun i => if i = 0 then (85 : ℝ) / 121 else 493 / 625
    -- Normalized marginals
    (∑ i : Fin 4, p_data i = 1) ∧
    (∑ i : Fin 4, p_ja i = 1) ∧
    -- Data-only: exact zero response
    ((∑ i : Fin 4, (p_data i) ^ 2 * q_data i) / (∑ i : Fin 4, (p_data i) ^ 2) -
      ∑ i : Fin 4, p_data i * q_data i = 0) ∧
    -- Joint: strictly positive response = +376/67925
    ((∑ i : Fin 4, (p_ja i) ^ 2 * q_joint i) / (∑ i : Fin 4, (p_ja i) ^ 2) -
      ∑ i : Fin 4, p_ja i * q_joint i = (376 : ℝ) / 67925) ∧
    -- Ancilla-only: strictly negative response = -1088/203775 on the same marginal p_ja
    ((∑ i : Fin 4, (p_ja i) ^ 2 * q_anc i) / (∑ i : Fin 4, (p_ja i) ^ 2) -
      ∑ i : Fin 4, p_ja i * q_anc i = -(1088 : ℝ) / 203775) ∧
    -- Strict sign ordering: Ancilla < Data = 0 < Joint
    ((∑ i : Fin 4, (p_ja i) ^ 2 * q_anc i) / (∑ i : Fin 4, (p_ja i) ^ 2) -
      ∑ i : Fin 4, p_ja i * q_anc i < 0) ∧
    (0 < (∑ i : Fin 4, (p_ja i) ^ 2 * q_joint i) / (∑ i : Fin 4, (p_ja i) ^ 2) -
      ∑ i : Fin 4, p_ja i * q_joint i) := by
  intro p_data q_data p_ja q_joint q_anc
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  have hD_data : (∑ i : Fin 4, (p_data i) ^ 2 * q_data i) / (∑ i : Fin 4, (p_data i) ^ 2) -
      ∑ i : Fin 4, p_data i * q_data i = 0 := by
    simp only [Fin.sum_univ_four, p_data, q_data, ite_true, h1, h2, h3, ite_false]
    norm_num
  have hD_joint : (∑ i : Fin 4, (p_ja i) ^ 2 * q_joint i) / (∑ i : Fin 4, (p_ja i) ^ 2) -
      ∑ i : Fin 4, p_ja i * q_joint i = (376 : ℝ) / 67925 := by
    simp only [Fin.sum_univ_four, p_ja, q_joint, ite_true, h1, h2, h3, ite_false]
    norm_num
  have hD_anc : (∑ i : Fin 4, (p_ja i) ^ 2 * q_anc i) / (∑ i : Fin 4, (p_ja i) ^ 2) -
      ∑ i : Fin 4, p_ja i * q_anc i = -(1088 : ℝ) / 203775 := by
    simp only [Fin.sum_univ_four, p_ja, q_anc, ite_true, h1, h2, h3, ite_false]
    norm_num
  refine ⟨?_, ?_, hD_data, hD_joint, hD_anc, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, p_data, ite_true, h1, h2, h3, ite_false]; norm_num
  · simp only [Fin.sum_univ_four, p_ja, ite_true, h1, h2, h3, ite_false]; norm_num
  · rw [hD_anc]; norm_num
  · rw [hD_joint]; norm_num

/-- **Theorem A.6a (Exact Traceless-Block Noise-Location Invariance Law for Arbitrary Mixed States)**:
For any initial (pure or mixed) bipartite state with branch probabilities `p_s` (`∑ p_s = 1`,
`C_0 = ∑ p_s²`) and traceless-block squared Hilbert–Schmidt norms `b_s = ‖X_s - (p_s/D_A)I_A‖₂²`,
both ideal Joint (`E_AP`) and Data-only (`E_A ⊗ I_P`) depolarizing channels of strength `ε`
scale every traceless block by `(1 - ε)` (`b'_s = (1 - ε)² b_s`). Consequently, the product `C · (Q - 1/D_A) = ∑ b_s` is strictly conserved across noise locations:
  `C_Joint (Q_Joint - 1/D_A) = C_Data (Q_Data - 1/D_A) = (1 - ε)² C_0 (Q_0 - 1/D_A)`. -/
theorem traceless_block_joint_data_conservation {ι : Type*} (s : Finset ι) (p b : ι → ℝ)
    {D_A ε : ℝ} (hS : s.Nonempty) (hp_sum : ∑ i ∈ s, p i = 1)
    (hC0_pos : 0 < ∑ i ∈ s, (p i) ^ 2)
    (hCJ_pos : 0 < ∑ i ∈ s, ((1 - ε) * p i + ε / (s.card : ℝ)) ^ 2) :
    let C0 : ℝ := ∑ i ∈ s, (p i) ^ 2
    let Q0 : ℝ := 1 / D_A + (∑ i ∈ s, b i) / C0
    let CJ : ℝ := ∑ i ∈ s, ((1 - ε) * p i + ε / (s.card : ℝ)) ^ 2
    let QJ : ℝ := 1 / D_A + (∑ i ∈ s, (1 - ε) ^ 2 * b i) / CJ
    let CD : ℝ := C0
    let QD : ℝ := 1 / D_A + (∑ i ∈ s, (1 - ε) ^ 2 * b i) / CD
    CJ * (QJ - 1 / D_A) = CD * (QD - 1 / D_A) ∧
    CD * (QD - 1 / D_A) = (1 - ε) ^ 2 * (C0 * (Q0 - 1 / D_A)) := by
  intro C0 Q0 CJ QJ CD QD
  have _ := hS
  have _ := hp_sum
  have hC0_ne : C0 ≠ 0 := ne_of_gt hC0_pos
  have hCJ_ne : CJ ≠ 0 := ne_of_gt hCJ_pos
  have hsum : ∑ i ∈ s, (1 - ε) ^ 2 * b i = (1 - ε) ^ 2 * ∑ i ∈ s, b i := by
    rw [← Finset.mul_sum]
  constructor
  · simp only [QJ, QD, CD]
    rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel₀ _ hCJ_ne, mul_div_cancel₀ _ hC0_ne]
  · simp only [QD, Q0, CD]
    rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel₀ _ hC0_ne,
        mul_div_cancel₀ _ hC0_ne, hsum]

/-- **Theorem A.6b (Universal Joint > Data-Only Matched-Purity Dominance for Arbitrary Mixed States)**:
Whenever a (possibly mixed) initial state has non-uniform ancilla probabilities (`C_0 > 1/D_P`,
i.e., `V > 0`) and non-trivial traceless branch signal (`∑ b_s > 0`), under any depolarizing
strength `ε ∈ (0, 1)`, Joint depolarization contracts the two-copy match rate (`C_Joint < C_Data`)
and therefore—by the exact noise-location invariance law `traceless_block_joint_data_conservation`—
strictly increases two-copy matched purity above Data-only depolarization: `Q_Joint > Q_Data`. -/
theorem joint_dominates_data_only_arbitrary_mixed_state {ι : Type*} (s : Finset ι) (p b : ι → ℝ)
    {D_A ε : ℝ} (hS : s.Nonempty) (hp_sum : ∑ i ∈ s, p i = 1)
    (hV_pos : 1 / (s.card : ℝ) < ∑ i ∈ s, (p i) ^ 2)
    (hb_pos : 0 < ∑ i ∈ s, b i) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let C0 : ℝ := ∑ i ∈ s, (p i) ^ 2
    let CJ : ℝ := ∑ i ∈ s, ((1 - ε) * p i + ε / (s.card : ℝ)) ^ 2
    let QJ : ℝ := 1 / D_A + (∑ i ∈ s, (1 - ε) ^ 2 * b i) / CJ
    let QD : ℝ := 1 / D_A + (∑ i ∈ s, (1 - ε) ^ 2 * b i) / C0
    CJ < C0 ∧ QD < QJ := by
  intro C0 CJ QJ QD
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hC0_pos : 0 < C0 := lt_trans (div_pos one_pos hcard_pos) hV_pos
  have hCJ_eq : CJ = (1 - ε) ^ 2 * C0 + (1 - (1 - ε) ^ 2) / (s.card : ℝ) := by
    have hpt : ∀ i ∈ s, ((1 - ε) * p i + ε / (s.card : ℝ)) ^ 2 =
        (1 - ε) ^ 2 * (p i) ^ 2 + (2 * (1 - ε) * ε / (s.card : ℝ)) * p i +
        (ε / (s.card : ℝ)) ^ 2 := fun i _ => by ring
    simp only [CJ, C0]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hp_sum, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
    ring
  have h1m_pos : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
  have hCJ_pos : 0 < CJ := by
    rw [hCJ_eq]
    have h1 : 0 < (1 - ε) ^ 2 * C0 := mul_pos (sq_pos_of_pos (by linarith)) hC0_pos
    have h2 : 0 < (1 - (1 - ε) ^ 2) / (s.card : ℝ) := div_pos h1m_pos hcard_pos
    linarith
  have hCJ_lt : CJ < C0 := by
    rw [hCJ_eq]
    have hdiff : C0 - ((1 - ε) ^ 2 * C0 + (1 - (1 - ε) ^ 2) / (s.card : ℝ)) =
        (1 - (1 - ε) ^ 2) * (C0 - 1 / (s.card : ℝ)) := by ring
    have hpos : 0 < (1 - (1 - ε) ^ 2) * (C0 - 1 / (s.card : ℝ)) :=
      mul_pos h1m_pos (by linarith)
    linarith
  have hnum_pos : 0 < ∑ i ∈ s, (1 - ε) ^ 2 * b i := by
    rw [← Finset.mul_sum]
    exact mul_pos (sq_pos_of_pos (by linarith)) hb_pos
  refine ⟨hCJ_lt, ?_⟩
  simp only [QD, QJ]
  have hdiv : (∑ i ∈ s, (1 - ε) ^ 2 * b i) / C0 < (∑ i ∈ s, (1 - ε) ^ 2 * b i) / CJ :=
    div_lt_div_of_pos_left hnum_pos hCJ_pos hCJ_lt
  linarith

end ProjectedPurification
