import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ProjectedPurification.GainPurityStability

/-!
# ProjectedPurification.LowGainBounds

Domain 4 of the formal verification suite for *Noise-Dependent Purification in Projected Quantum
Ensembles* (Appendix A, Theorems A.9 and A.10):
1. Linear trace-distance suppression and quadratic purity collapse on low-gain branches (`g ≤ δ`).
2. Exact high-gain threshold `g_*(ε, η)` and explicit algebraic lower bound.
3. Markov upper bound on the fraction of high-gain branches achieving target signal weight `w² ≥ 1 - η`.
-/

namespace ProjectedPurification

open scoped BigOperators

/-- Exact gain threshold `g_*(ε, η)` required to achieve pre-projection signal weight `w² ≥ 1 - η`. -/
noncomputable def highGainThreshold (ε η : ℝ) : ℝ :=
  (ε / (1 - ε)) * (Real.sqrt (1 - η) / (1 - Real.sqrt (1 - η)))

/-- **Theorem A.9a (Near-Null Signal Weight Suppression)**:
For any `0 < ε < 1` and `0 ≤ g ≤ δ`, `w(g, ε) ≤ ((1 - ε) / ε) · δ`. -/
theorem near_null_signalWeight_bound {g δ ε : ℝ}
    (hg : 0 ≤ g) (hδ : g ≤ δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    signalWeight g ε ≤ ((1 - ε) / ε) * δ := by
  unfold signalWeight
  have hd : 0 < (1 - ε) * g + ε := denom_pos hg hε0 hε1
  have hge : ε ≤ (1 - ε) * g + ε := by
    have : 0 ≤ (1 - ε) * g := mul_nonneg (by linarith) hg
    linarith
  have h1 : ((1 - ε) * g) / ((1 - ε) * g + ε) ≤ ((1 - ε) * g) / ε :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith) hg) hε0 hge
  have h2 : ((1 - ε) * g) / ε ≤ ((1 - ε) / ε) * δ := by
    have heq : ((1 - ε) * g) / ε = ((1 - ε) / ε) * g := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hδ (div_nonneg (by linarith) (le_of_lt hε0))
  exact le_trans h1 h2

/-- **Theorem A.9b (Linear Trace-Distance Bound on Low-Gain Branches)**:
`(1 - 1/D) · w(g, ε) ≤ (1 - 1/D) · ((1 - ε)/ε) · δ`. -/
theorem low_gain_trace_distance_bound {D g δ ε : ℝ}
    (hD : 1 < D) (hg : 0 ≤ g) (hδ : g ≤ δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - 1 / D) * signalWeight g ε ≤ (1 - 1 / D) * (((1 - ε) / ε) * δ) := by
  have hcoeff : 0 ≤ 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  exact mul_le_mul_of_nonneg_left (near_null_signalWeight_bound hg hδ hε0 hε1) hcoeff

/-- **Theorem A.9c (Quadratic Purity Collapse of Near-Null States)**:
`branchPurityPre D g ε - 1/D ≤ (1 - 1/D) · ((1 - ε)/ε)² · δ²`. -/
theorem near_null_quadratic_purity_collapse {D g δ ε : ℝ}
    (hD : 1 < D) (hg : 0 ≤ g) (hδ : g ≤ δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    branchPurityPre D g ε - 1 / D ≤ (1 - 1 / D) * (((1 - ε) / ε) ^ 2 * δ ^ 2) := by
  unfold branchPurityPre
  have hcoeff : 0 ≤ 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  have hw0 : 0 ≤ signalWeight g ε := signalWeight_nonneg hg hε0 hε1
  have hwle := near_null_signalWeight_bound hg hδ hε0 hε1
  have hsq : (signalWeight g ε) ^ 2 ≤ (((1 - ε) / ε) * δ) ^ 2 := by nlinarith
  have hring : (((1 - ε) / ε) * δ) ^ 2 = ((1 - ε) / ε) ^ 2 * δ ^ 2 := by ring
  rw [hring] at hsq
  have hsub : 1 / D + (1 - 1 / D) * (signalWeight g ε) ^ 2 - 1 / D =
      (1 - 1 / D) * (signalWeight g ε) ^ 2 := by ring
  rw [hsub]
  exact mul_le_mul_of_nonneg_left hsq hcoeff

/-- **Theorem A.10a (Exact High-Gain Threshold Equivalence)**:
For `0 < ε < 1`, `0 < η < 1`, and `g ≥ 0`, `w(g, ε)² ≥ 1 - η ↔ g ≥ highGainThreshold ε η`. -/
theorem high_gain_threshold_iff {g ε η : ℝ}
    (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    1 - η ≤ (signalWeight g ε) ^ 2 ↔ highGainThreshold ε η ≤ g := by
  have hw0 : 0 ≤ signalWeight g ε := signalWeight_nonneg hg hε0 hε1
  have h1η_pos : 0 < 1 - η := by linarith
  have hs_pos : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.mpr h1η_pos
  have hs_lt_one : Real.sqrt (1 - η) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have h1ms_pos : 0 < 1 - Real.sqrt (1 - η) := by linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hsq_iff : 1 - η ≤ (signalWeight g ε) ^ 2 ↔ Real.sqrt (1 - η) ≤ signalWeight g ε := by
    constructor
    · intro h
      have := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq hw0] at this
    · intro h
      have hsq := mul_le_mul h h (le_of_lt hs_pos) hw0
      rw [← sq, ← sq, Real.sq_sqrt (le_of_lt h1η_pos)] at hsq
      exact hsq
  rw [hsq_iff]
  unfold signalWeight highGainThreshold
  have hd_pos : 0 < (1 - ε) * g + ε := denom_pos hg hε0 hε1
  rw [le_div_iff₀ hd_pos]
  have hident :
      (ε / (1 - ε)) * (Real.sqrt (1 - η) / (1 - Real.sqrt (1 - η))) ≤ g ↔
        Real.sqrt (1 - η) * ((1 - ε) * g + ε) ≤ (1 - ε) * g := by
    have h1 : (ε / (1 - ε)) * (Real.sqrt (1 - η) / (1 - Real.sqrt (1 - η))) =
        (ε * Real.sqrt (1 - η)) / ((1 - ε) * (1 - Real.sqrt (1 - η))) := by
      rw [div_mul_div_comm]
    rw [h1, div_le_iff₀ (mul_pos h1ε_pos h1ms_pos)]
    constructor <;> intro h <;> linarith
  exact hident.symm

/-- **Theorem A.10b (Explicit Algebraic Lower Bound on `highGainThreshold`)**:
`highGainThreshold ε η ≥ 2 ε (1 - η) / (η (1 - ε))`. -/
theorem high_gain_threshold_lower_bound {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    (2 * ε * (1 - η)) / (η * (1 - ε)) ≤ highGainThreshold ε η := by
  unfold highGainThreshold
  have h1η_pos : 0 < 1 - η := by linarith
  have hs_pos : 0 < Real.sqrt (1 - η) := Real.sqrt_pos.mpr h1η_pos
  have hs_lt_one : Real.sqrt (1 - η) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have h1ms_pos : 0 < 1 - Real.sqrt (1 - η) := by linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  -- Since 0 < 1 - η < 1, we have 1 - η ≤ √(1 - η)
  have hle_sqrt : 1 - η ≤ Real.sqrt (1 - η) := by
    have hsq : (1 - η) ^ 2 ≤ 1 - η := by nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (le_of_lt h1η_pos)] at this
  have hfrac : 2 * (1 - η) / η ≤ Real.sqrt (1 - η) / (1 - Real.sqrt (1 - η)) := by
    rw [div_le_div_iff₀ hη0 h1ms_pos]
    have hprod : (1 - Real.sqrt (1 - η)) * (1 + Real.sqrt (1 - η)) = η := by
      have hsq : (Real.sqrt (1 - η)) ^ 2 = 1 - η := Real.sq_sqrt (le_of_lt h1η_pos)
      nlinarith
    have hmul : Real.sqrt (1 - η) * η =
        (Real.sqrt (1 - η) + (1 - η)) * (1 - Real.sqrt (1 - η)) := by
      have hsq : (Real.sqrt (1 - η)) ^ 2 = 1 - η := Real.sq_sqrt (le_of_lt h1η_pos)
      nlinarith
    nlinarith
  have hrew : (2 * ε * (1 - η)) / (η * (1 - ε)) = (ε / (1 - ε)) * (2 * (1 - η) / η) := by
    field_simp [ne_of_gt hη0, ne_of_gt h1ε_pos]
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hfrac (div_nonneg (le_of_lt hε0) (le_of_lt h1ε_pos))

/-- **Theorem A.10c (Markov High-Gain Branch Fraction Bound)**:
For any non-negative gain profile `g` with mean `1` and any threshold `g_star > 0`,
at most a `1 / g_star` fraction of branches can achieve `g_i ≥ g_star`. -/
theorem markov_high_gain_fraction_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ)
    (g_star : ℝ) (hS : s.Nonempty) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hmean : ∑ i ∈ s, g i = (s.card : ℝ)) (hstar : 0 < g_star) :
    ((s.filter (fun i => g_star ≤ g i)).card : ℝ) / (s.card : ℝ) ≤ 1 / g_star := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set T := s.filter (fun i => g_star ≤ g i)
  have hsub : T ⊆ s := Finset.filter_subset _ _
  have h1 : (T.card : ℝ) * g_star ≤ ∑ i ∈ T, g i := by
    calc (T.card : ℝ) * g_star
        = ∑ _i ∈ T, g_star := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, g i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
  have h2 : ∑ i ∈ T, g i ≤ ∑ i ∈ s, g i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hg i hi
  rw [hmean] at h2
  have h3 : (T.card : ℝ) * g_star ≤ (s.card : ℝ) := le_trans h1 h2
  rw [div_le_div_iff₀ hcard_pos hstar]
  linarith

/-- **Theorem A.10d (Target Signal-Weight Branch-Fraction Bound)**:
The fraction of branches achieving `w(g_i, ε)² ≥ 1 - η` is universally bounded by
`η (1 - ε) / (2 ε (1 - η))`. -/
theorem high_gain_branch_fraction_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ)
    {ε η : ℝ} (hS : s.Nonempty) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hmean : ∑ i ∈ s, g i = (s.card : ℝ))
    (hε0 : 0 < ε) (hε1 : ε < 1) (hη0 : 0 < η) (hη1 : η < 1) :
    ((s.filter (fun i => 1 - η ≤ (signalWeight (g i) ε) ^ 2)).card : ℝ) / (s.card : ℝ) ≤
      (η * (1 - ε)) / (2 * ε * (1 - η)) := by
  have hfilt_eq : s.filter (fun i => 1 - η ≤ (signalWeight (g i) ε) ^ 2) =
      s.filter (fun i => highGainThreshold ε η ≤ g i) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, h⟩
      exact ⟨hi, (high_gain_threshold_iff (hg i hi) hε0 hε1 hη0 hη1).mp h⟩
    · rintro ⟨hi, h⟩
      exact ⟨hi, (high_gain_threshold_iff (hg i hi) hε0 hε1 hη0 hη1).mpr h⟩
  rw [hfilt_eq]
  have hlb_pos : 0 < (2 * ε * (1 - η)) / (η * (1 - ε)) := by
    have h1 : 0 < 1 - η := by linarith
    have h2 : 0 < 1 - ε := by linarith
    positivity
  have hlb := high_gain_threshold_lower_bound hε0 hε1 hη0 hη1
  have hstar_pos : 0 < highGainThreshold ε η := lt_of_lt_of_le hlb_pos hlb
  have hmarkov := markov_high_gain_fraction_bound s g (highGainThreshold ε η) hS hg hmean hstar_pos
  have hinv : 1 / highGainThreshold ε η ≤ (η * (1 - ε)) / (2 * ε * (1 - η)) := by
    have heq : (η * (1 - ε)) / (2 * ε * (1 - η)) = 1 / ((2 * ε * (1 - η)) / (η * (1 - ε))) := by
      have h1 : 0 < 1 - η := by linarith
      have h2 : 0 < 1 - ε := by linarith
      field_simp
    rw [heq]
    exact one_div_le_one_div_of_le hlb_pos hlb
  exact le_trans hmarkov hinv

end ProjectedPurification
