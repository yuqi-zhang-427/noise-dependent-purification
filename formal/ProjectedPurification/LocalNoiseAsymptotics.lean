import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ProjectedPurification.PurificationAndLocation

/-!
# ProjectedPurification.LocalNoiseAsymptotics

Domain 7 of the formal verification suite for *Noise-Dependent Purification in Projected Quantum
Ensembles* (Appendix B, Theorems B.2 and B.3):
1. Exact branch-bias Parseval identity.
2. Exact unitary 2-design Weingarten formula for scrambled fault-ensemble branch bias, boundary
   evaluations at maximally mixed and pure limits, and double-suppression upper bound `γ / D_A`.
3. Positive-support upper bound on single-copy Born purification lift (`g_i ≥ g_min > 0`) and
   exact zero-gain versus positive-support splitting identity underlying the small-noise
   asymptotic dichotomy (Theorem B.3).
-/

namespace ProjectedPurification

open scoped BigOperators

/-- **Theorem B.2a (Exact Branch-Bias Parseval Identity)**:
For any probability vector `p : ι → ℝ` over `s` summing to `1`, the mean squared branch bias
`(1/|s|) ∑ (|s| p_i - 1)²` equals `|s| (∑ p_i²) - 1`. -/
theorem branchBiasVariance_parseval {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hS : s.Nonempty) (hsum : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, ((s.card : ℝ) * p i - 1) ^ 2) / (s.card : ℝ) =
      (s.card : ℝ) * (∑ i ∈ s, (p i) ^ 2) - 1 := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hc_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hc_pos
  have hpt : ∀ i ∈ s, ((s.card : ℝ) * p i - 1) ^ 2 =
      (s.card : ℝ) ^ 2 * (p i) ^ 2 - 2 * (s.card : ℝ) * p i + 1 := fun i _ => by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp [hc_ne]
  ring

/-- 2-design Weingarten identity coefficient `c_I(D_L, γ) = (D_L - γ) / (D_L (D_L² - 1))`. -/
noncomputable def weingartenCI (D_L γ : ℝ) : ℝ :=
  (D_L - γ) / (D_L * (D_L ^ 2 - 1))

/-- 2-design Weingarten swap coefficient `c_S(D_L, γ) = (D_L γ - 1) / (D_L (D_L² - 1))`. -/
noncomputable def weingartenCS (D_L γ : ℝ) : ℝ :=
  (D_L * γ - 1) / (D_L * (D_L ^ 2 - 1))

/-- Exact 2-design averaged branch-bias variance for fault purity `γ`. -/
noncomputable def twoDesignFaultBias (D_A D_P γ : ℝ) : ℝ :=
  ((D_P - 1) * ((D_A * D_P) * γ - 1)) / ((D_A * D_P) ^ 2 - 1)

/-- **Theorem B.2b (Exact 2-Design Weingarten Fault-Bias Contraction)**:
Contracting the exact 2-design twirl `c_I I + c_S S` against `Π_s^{⊗ 2}` (traces `D_A²` and `D_A`)
yields `D_P² (c_I D_A² + c_S D_A) - 1 = (D_P - 1)(D_L γ - 1) / (D_L² - 1)`. -/
theorem twoDesign_fault_bias_exact {D_A D_P γ : ℝ} (hA : 0 < D_A) (hP : 0 < D_P)
    (hL : 1 < D_A * D_P) :
    D_P ^ 2 * (weingartenCI (D_A * D_P) γ * D_A ^ 2 + weingartenCS (D_A * D_P) γ * D_A) - 1 =
      twoDesignFaultBias D_A D_P γ := by
  unfold weingartenCI weingartenCS twoDesignFaultBias
  have hL_pos : 0 < D_A * D_P := mul_pos hA hP
  have hL2_pos : 0 < (D_A * D_P) ^ 2 - 1 := by nlinarith
  have hL_ne : D_A * D_P ≠ 0 := ne_of_gt hL_pos
  have hL2_ne : (D_A * D_P) ^ 2 - 1 ≠ 0 := ne_of_gt hL2_pos
  field_simp [hL_ne, hL2_ne]
  ring

/-- **Theorem B.2c (Exact Boundary Checks)**:
At maximally mixed `γ = 1/D_L`, the fault bias vanishes identically;
at pure `γ = 1`, it recovers `V_Haar = (D_P - 1) / (D_A D_P + 1)`. -/
theorem twoDesign_fault_bias_max_mixed {D_A D_P : ℝ} (hA : 0 < D_A) (hP : 0 < D_P) :
    twoDesignFaultBias D_A D_P (1 / (D_A * D_P)) = 0 := by
  unfold twoDesignFaultBias
  have hL_ne : D_A * D_P ≠ 0 := ne_of_gt (mul_pos hA hP)
  have h1 : D_A * D_P * (1 / (D_A * D_P)) - 1 = 0 := by field_simp [hL_ne]
  rw [h1, mul_zero, zero_div]

theorem twoDesign_fault_bias_pure {D_A D_P : ℝ} (hL : 1 < D_A * D_P) :
    twoDesignFaultBias D_A D_P 1 = (D_P - 1) / (D_A * D_P + 1) := by
  unfold twoDesignFaultBias
  have h1 : (D_A * D_P) ^ 2 - 1 = (D_A * D_P - 1) * (D_A * D_P + 1) := by ring
  have hne1 : D_A * D_P - 1 ≠ 0 := by linarith
  have hne2 : D_A * D_P + 1 ≠ 0 := by linarith
  rw [mul_one, h1]
  field_simp [hne1, hne2]
  ring

/-- **Theorem B.2d (Double Suppression Bound for Scrambled Local Gate Faults)**:
For any fault ensemble of purity `γ ∈ [1/D_L, 1]` with `D_A ≥ 1, D_P ≥ 1, D_A D_P > 1`,
`0 ≤ twoDesignFaultBias D_A D_P γ ≤ γ / D_A`, suppressed simultaneously by fault-mixture
purity `γ ~ 1/K` and physical Hilbert-space dimension `1/D_A = 2⁻ⁿ`. -/
theorem twoDesign_fault_bias_double_suppression {D_A D_P γ : ℝ}
    (hA : 1 ≤ D_A) (hP : 1 ≤ D_P) (hL : 1 < D_A * D_P)
    (hγ_lo : 1 / (D_A * D_P) ≤ γ) (hγ_hi : γ ≤ 1) :
    0 ≤ twoDesignFaultBias D_A D_P γ ∧ twoDesignFaultBias D_A D_P γ ≤ γ / D_A := by
  unfold twoDesignFaultBias
  have hA_pos : 0 < D_A := by linarith
  have hL_pos : 0 < D_A * D_P := by linarith
  have hL2_pos : 0 < (D_A * D_P) ^ 2 - 1 := by nlinarith
  have hDγ : 1 ≤ D_A * D_P * γ := by
    have := (div_le_iff₀ hL_pos).mp hγ_lo
    linarith
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hL2_pos)
  · rw [div_le_div_iff₀ hL2_pos hA_pos]
    -- Algebraic identity: γ((D_A D_P)² - 1) - (D_P - 1)(D_A D_P γ - 1) D_A
    -- = D_A(D_P - 1) + γ(D_A² D_P - 1) ≥ 0.
    have hdiff : γ * ((D_A * D_P) ^ 2 - 1) - (D_P - 1) * (D_A * D_P * γ - 1) * D_A =
        D_A * (D_P - 1) + γ * (D_A ^ 2 * D_P - 1) := by ring
    have hγ_pos : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr hL_pos) hγ_lo
    have hA2P : 1 ≤ D_A ^ 2 * D_P := by nlinarith
    have hnn : 0 ≤ D_A * (D_P - 1) + γ * (D_A ^ 2 * D_P - 1) := by nlinarith
    linarith

/-- **Theorem B.3a (Lower-Bounded Gain Upper Bound on Single-Copy Linear-Born Boost)**:
When all branches satisfy `g_i ≥ g_min > 0`, the single-copy Born boost is bounded above by
`P_post (1 - 1/D) · (ε²(1-ε)² / ((1-ε)g_min + ε)) · V`. -/
theorem bornAvg_gmin_upper_bound {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {P_post D ε g_min : ℝ} (hP : 0 < P_post) (hD : 1 < D) (hS : s.Nonempty)
    (hgmin_nn : 0 ≤ g_min) (hgmin : ∀ i ∈ s, g_min ≤ g i)
    (hmean : ∑ i ∈ s, g i = (s.card : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    bornAvgPurity P_post D ε s g - flatPurity P_post D ε ≤
      P_post * (1 - 1 / D) * ((ε ^ 2 * (1 - ε) ^ 2) / ((1 - ε) * g_min + ε)) * gainVariance s g := by
  have hg : ∀ i ∈ s, 0 ≤ g i := fun i hi => le_trans hgmin_nn (hgmin i hi)
  rw [bornAvg_exact_boost_identity s g P_post D ε hS hg hmean hε0 hε1]
  unfold gainVariance
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcoeff : 0 < 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  have hdmin_pos : 0 < (1 - ε) * g_min + ε := denom_pos hgmin_nn hε0 hε1
  have hpt : ∀ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε) ≤
      (g i - 1) ^ 2 / ((1 - ε) * g_min + ε) := by
    intro i hi
    have hge : (1 - ε) * g_min + ε ≤ (1 - ε) * g i + ε := by
      have : (1 - ε) * g_min ≤ (1 - ε) * g i := mul_le_mul_of_nonneg_left (hgmin i hi) (by linarith)
      linarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) hdmin_pos hge
  have hsum_le : (∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) / (s.card : ℝ) ≤
      (∑ i ∈ s, (g i - 1) ^ 2) / (((1 - ε) * g_min + ε) * (s.card : ℝ)) := by
    have h1 : ∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε) ≤
        ∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g_min + ε) := Finset.sum_le_sum hpt
    rw [← Finset.sum_div] at h1
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hcard_pos)
    rwa [div_div] at h2
  have hpref_nn : 0 ≤ P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) := by
    have h1ε : 0 ≤ 1 - ε := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_le hpref_nn
  have heq : P_post * (1 - 1 / D) * (ε ^ 2 * (1 - ε) ^ 2) *
        ((∑ i ∈ s, (g i - 1) ^ 2) / (((1 - ε) * g_min + ε) * (s.card : ℝ))) =
      P_post * (1 - 1 / D) * ((ε ^ 2 * (1 - ε) ^ 2) / ((1 - ε) * g_min + ε)) *
        ((∑ i ∈ s, (g i - 1) ^ 2) / (s.card : ℝ)) := by
    have hd_ne : (1 - ε) * g_min + ε ≠ 0 := ne_of_gt hdmin_pos
    have hc_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    field_simp [hd_ne, hc_ne]
    left; ring
  linarith

/-- **Theorem B.3b (Exact Zero-Gain vs. Positive-Support Splitting Identity)**:
Splitting the exact rational Jensen identity into active branches (`g_i ≠ 0`) and exact zero-gain
branches (`Z = {i ∈ s | g_i = 0}`) separates the `O(ε²)` positive-support contribution from the
`Θ(ε)` exact zero-gain contribution `ε(1 - ε)² |Z| / D_P`, proving the small-noise asymptotic
dichotomy directly (`g_min > 0 ⇒ Θ(ε²)` vs. `Z ≠ ∅ ⇒ Θ(ε)`). -/
theorem bornAvg_zero_gain_split_identity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ) {P_post D ε : ℝ}
    (hS : s.Nonempty) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hmean : ∑ i ∈ s, g i = (s.card : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1) :
    bornAvgPurity P_post D ε s g - flatPurity P_post D ε =
      P_post * (1 - 1 / D) *
        (((ε ^ 2 * (1 - ε) ^ 2) / (s.card : ℝ)) *
            ∑ i ∈ s.filter (fun i => g i ≠ 0), (g i - 1) ^ 2 / ((1 - ε) * g i + ε) +
         (ε * (1 - ε) ^ 2) * ((s.filter (fun i => g i = 0)).card : ℝ) / (s.card : ℝ)) := by
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hS.card_pos)
  have hε_ne : ε ≠ 0 := ne_of_gt hε0
  rw [bornAvg_exact_boost_identity s g P_post D ε hS hg hmean hε0 hε1]
  have hsplit :
      ∑ i ∈ s, (g i - 1) ^ 2 / ((1 - ε) * g i + ε) =
        (∑ i ∈ s.filter (fun i => g i = 0), (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) +
        (∑ i ∈ s.filter (fun i => g i ≠ 0), (g i - 1) ^ 2 / ((1 - ε) * g i + ε)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hzero_part :
      ∑ i ∈ s.filter (fun i => g i = 0), (g i - 1) ^ 2 / ((1 - ε) * g i + ε) =
        ((s.filter (fun i => g i = 0)).card : ℝ) / ε := by
    have hpt : ∀ i ∈ s.filter (fun i => g i = 0),
        (g i - 1) ^ 2 / ((1 - ε) * g i + ε) = 1 / ε := by
      intro i hi
      have hgi : g i = 0 := (Finset.mem_filter.mp hi).2
      rw [hgi]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsplit, hzero_part]
  field_simp [hcard_ne, hε_ne]
  ring

end ProjectedPurification
