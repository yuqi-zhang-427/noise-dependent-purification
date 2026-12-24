import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# ProjectedPurification.GainPurityStability

Domain 2 of the formal verification suite for *Noise-Dependent Purification in Projected Quantum
Ensembles* (Appendix A, Theorems A.1 and A.2):
1. Exact linear signal-to-noise ratio scaling `w(g, ε) / (1 - w(g, ε)) = g · (1 - ε) / ε`.
2. Strict monotonicity of conditional branch purity and exact threshold at `g = 1`.
3. Null-branch floor `P_post / D` and strict post-projection ceiling `P_post`.
4. Normed-space perturbation stability for conditional state normalization, purity Lipschitz
   constant 2, and linear ancilla gain contraction.
-/

namespace ProjectedPurification

/-- Pre-projection signal weight `w(g, ε) = (1 - ε) g / ((1 - ε) g + ε)`. -/
noncomputable def signalWeight (g ε : ℝ) : ℝ :=
  ((1 - ε) * g) / ((1 - ε) * g + ε)

/-- Pre-projection branch purity `Tr(ρ_s^2) = 1/D + (1 - 1/D) w(g, ε)²`. -/
noncomputable def branchPurityPre (D g ε : ℝ) : ℝ :=
  (1 / D) + (1 - 1 / D) * (signalWeight g ε) ^ 2

/-- Full two-stage branch purity `P_post · branchPurityPre(D, g, ε)`. -/
noncomputable def branchPurityTwoStage (P_post D g ε : ℝ) : ℝ :=
  P_post * branchPurityPre D g ε

lemma denom_pos {g ε : ℝ} (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < (1 - ε) * g + ε := by
  have h1 : 0 ≤ (1 - ε) * g := mul_nonneg (by linarith) hg
  linarith

lemma signalWeight_at_zero (ε : ℝ) : signalWeight 0 ε = 0 := by
  unfold signalWeight; simp

lemma signalWeight_at_one (ε : ℝ) : signalWeight 1 ε = 1 - ε := by
  unfold signalWeight
  rw [mul_one]
  have : 1 - ε + ε = 1 := by ring
  rw [this, div_one]

lemma signalWeight_nonneg {g ε : ℝ} (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 ≤ signalWeight g ε := by
  unfold signalWeight
  exact div_nonneg (mul_nonneg (by linarith) hg) (le_of_lt (denom_pos hg hε0 hε1))

lemma signalWeight_lt_one {g ε : ℝ} (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    signalWeight g ε < 1 := by
  unfold signalWeight
  rw [div_lt_one (denom_pos hg hε0 hε1)]
  linarith

lemma one_sub_signalWeight {g ε : ℝ} (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - signalWeight g ε = ε / ((1 - ε) * g + ε) := by
  unfold signalWeight
  have hd : (1 - ε) * g + ε ≠ 0 := ne_of_gt (denom_pos hg hε0 hε1)
  field_simp

/-- **Theorem A.1a (Exact Linear SNR Amplification)**:
Non-isometric projection amplifies the signal-to-noise ratio linearly by the norm gain `g`. -/
theorem snr_linear_amplification {g ε : ℝ} (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    signalWeight g ε / (1 - signalWeight g ε) = g * ((1 - ε) / ε) := by
  rw [one_sub_signalWeight hg hε0 hε1]
  unfold signalWeight
  have hd : (1 - ε) * g + ε ≠ 0 := ne_of_gt (denom_pos hg hε0 hε1)
  have hε_ne : ε ≠ 0 := ne_of_gt hε0
  field_simp
  ring

/-- **Theorem A.1b**: `signalWeight` is strictly increasing in `g ≥ 0`. -/
theorem signalWeight_strictMono {g₁ g₂ ε : ℝ} (hg₁ : 0 ≤ g₁) (hgt : g₁ < g₂)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    signalWeight g₁ ε < signalWeight g₂ ε := by
  unfold signalWeight
  have hd1 := denom_pos hg₁ hε0 hε1
  have hd2 := denom_pos (le_trans hg₁ (le_of_lt hgt)) hε0 hε1
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff : (1 - ε) * g₂ * ((1 - ε) * g₁ + ε) - (1 - ε) * g₁ * ((1 - ε) * g₂ + ε) =
      ε * (1 - ε) * (g₂ - g₁) := by ring
  have hpos : 0 < ε * (1 - ε) * (g₂ - g₁) := by
    have h1 : 0 < 1 - ε := by linarith
    have h2 : 0 < g₂ - g₁ := by linarith
    positivity
  linarith

/-- **Theorem A.1c**: Two-stage branch purity is strictly increasing in `g ≥ 0`. -/
theorem branchPurityTwoStage_strictMono {P_post D g₁ g₂ ε : ℝ}
    (hP : 0 < P_post) (hD : 1 < D) (hg₁ : 0 ≤ g₁) (hgt : g₁ < g₂)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    branchPurityTwoStage P_post D g₁ ε < branchPurityTwoStage P_post D g₂ ε := by
  unfold branchPurityTwoStage branchPurityPre
  have hcoeff : 0 < 1 - 1 / D := by
    have h1 : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  have hw1 : 0 ≤ signalWeight g₁ ε := signalWeight_nonneg hg₁ hε0 hε1
  have hwlt : signalWeight g₁ ε < signalWeight g₂ ε := signalWeight_strictMono hg₁ hgt hε0 hε1
  have hsq : (signalWeight g₁ ε) ^ 2 < (signalWeight g₂ ε) ^ 2 := by nlinarith
  have hpre : (1 / D) + (1 - 1 / D) * (signalWeight g₁ ε) ^ 2 <
      (1 / D) + (1 - 1 / D) * (signalWeight g₂ ε) ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hpre hP

/-- **Theorem A.1d (Exact Self-Purification Criterion)**:
Conditional purification above the unit-gain / flat-Clifford baseline occurs iff `g > 1`. -/
theorem self_purification_iff_gain_gt_one {P_post D g ε : ℝ}
    (hP : 0 < P_post) (hD : 1 < D) (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    branchPurityTwoStage P_post D 1 ε < branchPurityTwoStage P_post D g ε ↔ 1 < g := by
  constructor
  · intro hlt
    by_contra hle
    push_neg at hle
    rcases lt_or_eq_of_le hle with hlt1 | heq1
    · have := branchPurityTwoStage_strictMono hP hD hg hlt1 hε0 hε1
      linarith
    · rw [heq1] at hlt
      exact lt_irrefl _ hlt
  · intro hg1
    exact branchPurityTwoStage_strictMono hP hD zero_le_one hg1 hε0 hε1

/-- **Theorem A.1e (Exact Noise-Amplification Criterion)**:
Branch purity degrades below the flat baseline iff `g < 1`. -/
theorem noise_amplification_iff_gain_lt_one {P_post D g ε : ℝ}
    (hP : 0 < P_post) (hD : 1 < D) (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    branchPurityTwoStage P_post D g ε < branchPurityTwoStage P_post D 1 ε ↔ g < 1 := by
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    rcases lt_or_eq_of_le hge with hgt1 | heq1
    · have := branchPurityTwoStage_strictMono hP hD zero_le_one hgt1 hε0 hε1
      linarith
    · rw [← heq1] at hlt
      exact lt_irrefl _ hlt
  · intro hlt1
    exact branchPurityTwoStage_strictMono hP hD hg hlt1 hε0 hε1

/-- **Theorem A.1f (Null-State Thermal Floor and Unfilterable Post-Projection Ceiling)**:
At `g = 0`, purity hits `P_post / D`; for all finite `g ≥ 0`, purity stays strictly below `P_post`. -/
theorem branchPurityTwoStage_at_zero (P_post D ε : ℝ) :
    branchPurityTwoStage P_post D 0 ε = P_post / D := by
  unfold branchPurityTwoStage branchPurityPre
  rw [signalWeight_at_zero]
  ring

theorem branchPurityTwoStage_lt_ceiling {P_post D g ε : ℝ}
    (hP : 0 < P_post) (hD : 1 < D) (hg : 0 ≤ g) (hε0 : 0 < ε) (hε1 : ε < 1) :
    branchPurityTwoStage P_post D g ε < P_post := by
  unfold branchPurityTwoStage branchPurityPre
  have hcoeff : 0 < 1 - 1 / D := by
    have : 1 / D < 1 := (div_lt_one (by linarith)).mpr hD
    linarith
  have hw0 := signalWeight_nonneg hg hε0 hε1
  have hw1 := signalWeight_lt_one hg hε0 hε1
  have hsq : (signalWeight g ε) ^ 2 < 1 := by nlinarith
  have hpre : (1 / D) + (1 - 1 / D) * (signalWeight g ε) ^ 2 < 1 := by nlinarith
  nlinarith

/-- **Theorem A.2a (General Local-Noise Normalization Stability Bound)**:
In any real normed vector space (in particular Hermitian operators under Hilbert–Schmidt norm),
perturbing an unnormalized branch operator `A` (with `‖A‖ ≤ q`) by a local-noise residual `E`
with trace bias `δ` (`|δ| < q`) shifts the normalized conditional state by at most
`(‖E‖ + |δ|) / (q - |δ|)`. -/
theorem local_noise_normalization_stability {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {A E : V} {q δ : ℝ} (hq : 0 < q) (hδ : |δ| < q) (hA : ‖A‖ ≤ q) :
    ‖(q + δ)⁻¹ • (A + E) - q⁻¹ • A‖ ≤ (‖E‖ + |δ|) / (q - |δ|) := by
  have hqδ_pos : 0 < q + δ := by
    have := neg_abs_le δ; linarith
  have hqδ_ge : q - |δ| ≤ q + δ := by
    have := neg_abs_le δ; linarith
  have hq_sub_pos : 0 < q - |δ| := by linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hqδ_ne : q + δ ≠ 0 := ne_of_gt hqδ_pos
  have hident : (q + δ)⁻¹ • (A + E) - q⁻¹ • A =
      (q + δ)⁻¹ • (E - (δ / q) • A) := by
    have hscal : (q + δ)⁻¹ - q⁻¹ = -((q + δ)⁻¹ * (δ / q)) := by
      field_simp [hq_ne, hqδ_ne]
    calc (q + δ)⁻¹ • (A + E) - q⁻¹ • A
        = (q + δ)⁻¹ • E + ((q + δ)⁻¹ • A - q⁻¹ • A) := by rw [smul_add]; abel
      _ = (q + δ)⁻¹ • E + ((q + δ)⁻¹ - q⁻¹) • A := by rw [sub_smul]
      _ = (q + δ)⁻¹ • E + (-((q + δ)⁻¹ * (δ / q))) • A := by rw [hscal]
      _ = (q + δ)⁻¹ • E - (q + δ)⁻¹ • ((δ / q) • A) := by
            rw [neg_smul, ← sub_eq_add_neg, mul_smul]
      _ = (q + δ)⁻¹ • (E - (δ / q) • A) := by rw [← smul_sub]
  rw [hident, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hqδ_pos]
  have htri : ‖E - (δ / q) • A‖ ≤ ‖E‖ + |δ| := by
    calc ‖E - (δ / q) • A‖
        ≤ ‖E‖ + ‖(δ / q) • A‖ := norm_sub_le _ _
      _ = ‖E‖ + |δ / q| * ‖A‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖E‖ + (|δ| / q) * ‖A‖ := by rw [abs_div, abs_of_pos hq]
      _ ≤ ‖E‖ + (|δ| / q) * q := by
          gcongr
      _ = ‖E‖ + |δ| := by field_simp
  have hnum_nn : 0 ≤ ‖E‖ + |δ| := add_nonneg (norm_nonneg _) (abs_nonneg _)
  calc (q + δ)⁻¹ * ‖E - (δ / q) • A‖
      ≤ (q + δ)⁻¹ * (‖E‖ + |δ|) := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt hqδ_pos))
    _ = (‖E‖ + |δ|) / (q + δ) := by rw [div_eq_inv_mul]
    _ ≤ (‖E‖ + |δ|) / (q - |δ|) := by
        exact div_le_div_of_nonneg_left hnum_nn hq_sub_pos hqδ_ge

/-- **Theorem A.2b (Induced Purity Perturbation Bound)**:
For any two normalized density matrices (`‖X‖₂ ≤ 1`, `‖Y‖₂ ≤ 1`),
`|‖X‖₂² - ‖Y‖₂²| ≤ 2 · ‖X - Y‖₂`. -/
theorem purity_lipschitz_two {V : Type*} [SeminormedAddCommGroup V]
    {X Y : V} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    |‖X‖ ^ 2 - ‖Y‖ ^ 2| ≤ 2 * ‖X - Y‖ := by
  have hfac : ‖X‖ ^ 2 - ‖Y‖ ^ 2 = (‖X‖ - ‖Y‖) * (‖X‖ + ‖Y‖) := by ring
  rw [hfac, abs_mul]
  have hsum_nn : 0 ≤ ‖X‖ + ‖Y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [abs_of_nonneg hsum_nn]
  have h1 : |‖X‖ - ‖Y‖| ≤ ‖X - Y‖ := abs_norm_sub_norm_le X Y
  have h2 : ‖X‖ + ‖Y‖ ≤ 2 := by linarith
  calc |‖X‖ - ‖Y‖| * (‖X‖ + ‖Y‖)
      ≤ ‖X - Y‖ * 2 := mul_le_mul h1 h2 hsum_nn (norm_nonneg _)
    _ = 2 * ‖X - Y‖ := mul_comm _ _

/-- **Theorem A.2c (Late-Ancilla Gain Contraction)**:
Linear ancilla mixing `g_obs = (1 - α) g + α` (`0 < α < 1`) preserves mean `1` while contracting
deviations `g_obs - 1 = (1 - α)(g - 1)` strictly toward `1`. -/
theorem late_ancilla_gain_contraction {g α : ℝ} :
    ((1 - α) * g + α) - 1 = (1 - α) * (g - 1) := by ring

end ProjectedPurification
