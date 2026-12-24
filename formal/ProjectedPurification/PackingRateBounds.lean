import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ProjectedPurification.EffectiveDepthMargin

/-!
# ProjectedPurification.PackingRateBounds

Domain 8 of the formal verification suite for *Noise-Dependent Purification in Projected Quantum
Ensembles* (Appendix B, Theorem B.7(1–2)):
1. Effective magic–depth rate model `M(x, N_T)`, Clifford vanishing at `N_T = 0`, strict
   monotonicity in `N_T`, exact threshold equivalence `N_T > N_T*(τ)`, and hard noise ceiling.
2. Geometric packing excess bounds from spherical-cap covering on `ℂP^{D_A - 1}` and disjoint
   metric ball packing in `ℝ^{4^n - 1}`.
-/

namespace ProjectedPurification

/-! ### Theorem B.7(1) — Effective Magic–Depth Rate Model `M(x, N_T)` -/

/-- Unified Magic–Depth worst-case Hilbert–Schmidt margin `M(x, N_T)` (`x = d - d_0 ≥ 0`). -/
noncomputable def magicDepthMargin (P_post G_haar β Γ lam N_T x : ℝ) : ℝ :=
  (1 - Real.exp (-β * N_T)) * effectiveDepthMargin P_post G_haar Γ lam x

/-- Critical Magic threshold `N_T*(τ) = (1/β) ln(M_full* / (M_full* - τ))`. -/
noncomputable def criticalMagicThreshold (β M_full τ : ℝ) : ℝ :=
  (1 / β) * Real.log (M_full / (M_full - τ))

/-- **Theorem B.7(1)a (Clifford Collapse across All Depths)**:
At `N_T = 0`, the unified margin vanishes identically at every depth `x`. -/
theorem magicDepthMargin_clifford_zero (P_post G_haar β Γ lam x : ℝ) :
    magicDepthMargin P_post G_haar β Γ lam 0 x = 0 := by
  unfold magicDepthMargin
  simp

/-- **Theorem B.7(1)b (Strict Monotonicity in Magic Budget `N_T`)**:
For any positive depth offset `x > 0`, `magicDepthMargin` is strictly increasing in `N_T ≥ 0`. -/
theorem magicDepthMargin_strictMono_NT {P_post G_haar β Γ lam x N₁ N₂ : ℝ}
    (hP : 0 < P_post) (hG : G_haar < 1) (hβ : 0 < β) (hlam : 0 < lam)
    (hx : 0 < x) (hlt : N₁ < N₂) :
    magicDepthMargin P_post G_haar β Γ lam N₁ x <
      magicDepthMargin P_post G_haar β Γ lam N₂ x := by
  unfold magicDepthMargin
  have hgm_pos : 0 < effectiveDepthMargin P_post G_haar Γ lam x := by
    unfold effectiveDepthMargin
    have h1 : 0 < 1 - G_haar := by linarith
    have h2 : 0 < Real.exp (-Γ * x) := Real.exp_pos _
    have h3 : 0 < 1 - Real.exp (-lam * x) := by
      have : Real.exp (-lam * x) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    positivity
  have hexp_lt : Real.exp (-β * N₂) < Real.exp (-β * N₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hfac_lt : 1 - Real.exp (-β * N₁) < 1 - Real.exp (-β * N₂) := by linarith
  exact mul_lt_mul_of_pos_right hfac_lt hgm_pos

/-- **Theorem B.7(1)c (Exact Critical Magic Threshold Equivalence)**:
At the effective optimal depth `x*`, the peak margin exceeds target threshold `τ` (`0 < τ < M_full*`)
**if and only if** the Magic budget satisfies `N_T > N_T*(τ) = (1/β) ln(M_full* / (M_full* - τ))`. -/
theorem critical_magic_threshold_iff {P_post G_haar β Γ lam N_T τ : ℝ}
    (hβ : 0 < β) (hΓ : 0 < Γ) (hlam : 0 < lam)
    (hτ0 : 0 < τ) (hτ_lt : τ < optimalDepthPeak P_post G_haar Γ lam) :
    τ < magicDepthMargin P_post G_haar β Γ lam N_T (optimalDepthOffset Γ lam) ↔
      criticalMagicThreshold β (optimalDepthPeak P_post G_haar Γ lam) τ < N_T := by
  set Mstar := optimalDepthPeak P_post G_haar Γ lam
  have hM_pos : 0 < Mstar := lt_trans hτ0 hτ_lt
  have hdiff_pos : 0 < Mstar - τ := by linarith
  unfold magicDepthMargin criticalMagicThreshold
  rw [effectiveDepthMargin_at_xstar hΓ hlam]
  change τ < (1 - Real.exp (-β * N_T)) * Mstar ↔ (1 / β) * Real.log (Mstar / (Mstar - τ)) < N_T
  have h1 : τ < (1 - Real.exp (-β * N_T)) * Mstar ↔
      Real.exp (-β * N_T) < (Mstar - τ) / Mstar := by
    rw [lt_div_iff₀ hM_pos]
    constructor <;> intro h <;> linarith
  rw [h1]
  have h2 : Real.exp (-β * N_T) < (Mstar - τ) / Mstar ↔
      -β * N_T < Real.log ((Mstar - τ) / Mstar) :=
    ⟨fun h => by
        have := Real.log_lt_log (Real.exp_pos _) h
        rwa [Real.log_exp] at this,
     fun h => by
        have := Real.exp_lt_exp.mpr h
        rwa [Real.exp_log (div_pos hdiff_pos hM_pos)] at this⟩
  rw [h2]
  have hlog_neg : Real.log ((Mstar - τ) / Mstar) = -Real.log (Mstar / (Mstar - τ)) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_neg]
  have h3 : -β * N_T < -Real.log (Mstar / (Mstar - τ)) ↔
      Real.log (Mstar / (Mstar - τ)) < β * N_T := by
    constructor <;> intro h <;> linarith
  rw [h3]
  have h4 : (1 / β) * Real.log (Mstar / (Mstar - τ)) = Real.log (Mstar / (Mstar - τ)) / β := by ring
  rw [h4, div_lt_iff₀ hβ]
  constructor <;> intro h <;> linarith

/-- **Theorem B.7(1)d (Hard Noise Ceiling across All Magic Budgets and Depths)**:
If the full-magic effective peak satisfies `M_full* ≤ τ`, then no depth `x ≥ 0` and no finite
Magic budget `N_T ≥ 0` can reach separation margin `τ`. -/
theorem unified_noise_ceiling {P_post G_haar β Γ lam N_T x τ : ℝ}
    (hP : 0 < P_post) (hG : G_haar < 1) (hΓ : 0 < Γ) (hlam : 0 < lam)
    (hx : 0 ≤ x) (hMle : optimalDepthPeak P_post G_haar Γ lam ≤ τ) :
    magicDepthMargin P_post G_haar β Γ lam N_T x < τ := by
  unfold magicDepthMargin
  have hgm_le := effectiveDepthMargin_le_peak hP hG hΓ hlam hx
  have hgm_nn : 0 ≤ effectiveDepthMargin P_post G_haar Γ lam x := by
    unfold effectiveDepthMargin
    have h1 : 0 < 1 - G_haar := by linarith
    have h2 : 0 < Real.exp (-Γ * x) := Real.exp_pos _
    have h3 : 0 ≤ 1 - Real.exp (-lam * x) := by
      have : Real.exp (-lam * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    positivity
  have hM_pos : 0 < optimalDepthPeak P_post G_haar Γ lam := by
    unfold optimalDepthPeak
    have h1 : 0 < 1 - G_haar := by linarith
    have h2 : 0 < lam / (lam + Γ) := div_pos hlam (by linarith)
    have h3 : 0 < (Γ / (lam + Γ)) ^ (Γ / lam) := Real.rpow_pos_of_pos (div_pos hΓ (by linarith)) _
    positivity
  have hfac_lt_one : 1 - Real.exp (-β * N_T) < 1 := by
    have : 0 < Real.exp (-β * N_T) := Real.exp_pos _
    linarith
  rcases eq_or_lt_of_le hgm_nn with hzero | hpos
  · rw [← hzero, mul_zero]; linarith
  · have hstep1 : (1 - Real.exp (-β * N_T)) * effectiveDepthMargin P_post G_haar Γ lam x <
        1 * effectiveDepthMargin P_post G_haar Γ lam x :=
      mul_lt_mul_of_pos_right hfac_lt_one hpos
    linarith

/-! ### Theorem B.7(2) — Geometric Packing Excess Bounds (`m_max`) -/

/-- Base-2 logarithm `log₂(x) = ln(x) / ln(2)`. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- **Theorem B.7(2)a (Exact `ℂP^{D - 1}` Cap-Covering Exponential Lower Bound)**:
If a maximal `η`-separated ensemble of `M` states covers unit probability mass with spherical cap
measure `(1 - η)^(D - 1)` (`M · (1 - η)^(D - 1) ≥ 1`, `0 < η < 1`), then
`M ≥ (1 - η)^{-(D - 1)} ≥ exp((D - 1) η)`. -/
theorem cap_covering_exponential_lower_bound {D : ℕ} {M η : ℝ}
    (hη1 : η < 1)
    (hcov : 1 ≤ M * (1 - η) ^ (D - 1)) :
    Real.exp (((D - 1 : ℕ) : ℝ) * η) ≤ M := by
  have h1η_pos : 0 < 1 - η := by linarith
  have hpow_pos : 0 < (1 - η) ^ (D - 1) := pow_pos h1η_pos _
  -- Elementary bound: 1 - η ≤ exp(-η), so (1 - η)^(D-1) ≤ exp(-(D-1) η)
  have hstep : 1 - η ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  have hpow_le : (1 - η) ^ (D - 1) ≤ Real.exp (-(((D - 1 : ℕ) : ℝ) * η)) := by
    calc (1 - η) ^ (D - 1)
        ≤ (Real.exp (-η)) ^ (D - 1) := pow_le_pow_left₀ (le_of_lt h1η_pos) hstep _
      _ = Real.exp (((D - 1 : ℕ) : ℝ) * (-η)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(((D - 1 : ℕ) : ℝ) * η)) := by ring_nf
  have hM_nn : 0 ≤ M := by
    by_contra hneg
    push_neg at hneg
    have : M * (1 - η) ^ (D - 1) < 0 := mul_neg_of_neg_of_pos hneg hpow_pos
    linarith
  have hmul : 1 ≤ M * Real.exp (-(((D - 1 : ℕ) : ℝ) * η)) :=
    le_trans hcov (mul_le_mul_of_nonneg_left hpow_le hM_nn)
  rw [Real.exp_neg] at hmul
  have hexp_pos : 0 < Real.exp (((D - 1 : ℕ) : ℝ) * η) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hexp_pos)
  rw [one_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp_pos), mul_one] at h2
  exact h2

/-- **Theorem B.7(2)b (Explicit Noisy Packing-Excess Lower Bound)**:
Under two-stage noise `(ε, P_post)` and target margin `0 < τ < P_post (1 - ε)²`,
any maximal `τ`-separated packing (`M · (τ / (P_post (1 - ε)²))^(2^n - 1) ≥ 1`) achieves
`log₂ M - n ≥ (2^n - 1) · log₂(P_post (1 - ε)² / τ) - n` packing-excess qubits above `n`. -/
theorem geometric_packing_excess_lower_bound {n : ℕ} {M P_post ε τ : ℝ}
    (hP : 0 < P_post) (hε1 : ε < 1) (hτ0 : 0 < τ)
    (hcov : 1 ≤ M * (τ / (P_post * (1 - ε) ^ 2)) ^ (2 ^ n - 1)) :
    (((2 ^ n - 1 : ℕ) : ℝ) * log2 ((P_post * (1 - ε) ^ 2) / τ) - (n : ℝ)) ≤
      log2 M - (n : ℝ) := by
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hsig_pos : 0 < P_post * (1 - ε) ^ 2 := mul_pos hP (sq_pos_of_pos h1ε_pos)
  have hrat_pos : 0 < τ / (P_post * (1 - ε) ^ 2) := div_pos hτ0 hsig_pos
  have hpow_pos : 0 < (τ / (P_post * (1 - ε) ^ 2)) ^ (2 ^ n - 1) := pow_pos hrat_pos _
  have hM_pos : 0 < M := by
    by_contra hle
    push_neg at hle
    have : M * (τ / (P_post * (1 - ε) ^ 2)) ^ (2 ^ n - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hpow_pos)
    linarith
  have hM_ge : ((P_post * (1 - ε) ^ 2) / τ) ^ (2 ^ n - 1) ≤ M := by
    have hinv : ((P_post * (1 - ε) ^ 2) / τ) ^ (2 ^ n - 1) =
        ((τ / (P_post * (1 - ε) ^ 2)) ^ (2 ^ n - 1))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_right hcov (inv_nonneg.mpr (le_of_lt hpow_pos))
    rw [one_mul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpow_pos), mul_one] at hmul
    exact hmul
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log (((P_post * (1 - ε) ^ 2) / τ) ^ (2 ^ n - 1)) ≤ Real.log M :=
    Real.log_le_log (pow_pos (div_pos hsig_pos hτ0) _) hM_ge
  rw [Real.log_pow] at hlog_le
  unfold log2
  have hdiv := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
  have hrew : (((2 ^ n - 1 : ℕ) : ℝ) * Real.log (P_post * (1 - ε) ^ 2 / τ)) / Real.log 2 =
      ((2 ^ n - 1 : ℕ) : ℝ) * (Real.log (P_post * (1 - ε) ^ 2 / τ) / Real.log 2) := by ring
  linarith

/-- **Theorem B.7(2)c (Explicit Noisy Packing-Excess Upper Bound — Euclidean Volume Packing)**:
For any `M` states whose traceless Hilbert–Schmidt representatives lie inside the ball of radius
`R = √(P_max - 2⁻ⁿ)` in `ℝ^{4^n - 1}` with disjoint `r = √(τ/2)` balls satisfying volume
monotonicity `M · r^(4^n - 1) ≤ (R + r)^(4^n - 1)`, the packing-excess qubit count is
strictly bounded above by:
`log₂ M - n ≤ (4^n - 1) · log₂(1 + √(2 (P_max - 2⁻ⁿ) / τ)) - n`. -/
theorem geometric_packing_excess_upper_bound {n : ℕ} {M P_max τ : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (hP : (1 : ℝ) / (2 : ℝ) ^ n ≤ P_max)
    (hvol : M * (Real.sqrt (τ / 2)) ^ (4 ^ n - 1) ≤
      (Real.sqrt (P_max - 1 / (2 : ℝ) ^ n) + Real.sqrt (τ / 2)) ^ (4 ^ n - 1)) :
    log2 M - (n : ℝ) ≤
      (((4 ^ n - 1 : ℕ) : ℝ) * log2 (1 + Real.sqrt (2 * (P_max - 1 / (2 : ℝ) ^ n) / τ)) - (n : ℝ)) := by
  have hr_pos : 0 < Real.sqrt (τ / 2) := Real.sqrt_pos.mpr (by linarith)
  have hrpow_pos : 0 < (Real.sqrt (τ / 2)) ^ (4 ^ n - 1) := pow_pos hr_pos _
  have hR_nn : 0 ≤ P_max - 1 / (2 : ℝ) ^ n := by linarith
  have hratio : (Real.sqrt (P_max - 1 / (2 : ℝ) ^ n) + Real.sqrt (τ / 2)) / Real.sqrt (τ / 2) =
      1 + Real.sqrt (2 * (P_max - 1 / (2 : ℝ) ^ n) / τ) := by
    rw [add_div, div_self (ne_of_gt hr_pos), add_comm]
    congr 1
    rw [← Real.sqrt_div hR_nn]
    congr 1
    field_simp [ne_of_gt hτ]
    ring
  have hM_le : M ≤ (1 + Real.sqrt (2 * (P_max - 1 / (2 : ℝ) ^ n) / τ)) ^ (4 ^ n - 1) := by
    rw [← hratio, div_pow, le_div_iff₀ hrpow_pos]
    exact hvol
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log M ≤
      Real.log ((1 + Real.sqrt (2 * (P_max - 1 / (2 : ℝ) ^ n) / τ)) ^ (4 ^ n - 1)) :=
    Real.log_le_log hM hM_le
  rw [Real.log_pow] at hlog_le
  unfold log2
  have hdiv := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
  have hrew : (((4 ^ n - 1 : ℕ) : ℝ) *
        Real.log (1 + Real.sqrt (2 * (P_max - 1 / (2 : ℝ) ^ n) / τ))) / Real.log 2 =
      ((4 ^ n - 1 : ℕ) : ℝ) *
        (Real.log (1 + Real.sqrt (2 * (P_max - 1 / (2 : ℝ) ^ n) / τ)) / Real.log 2) := by ring
  linarith

/-- **Theorem B.7(2)d (Exact Metric Ball-Packing Geometry for Traceless States)**:
In any metric space (in particular traceless Hermitian operators under Hilbert–Schmidt norm),
`2 r`-separated centers inside the `R`-ball generate pairwise disjoint open `r`-balls all
contained inside the `(R + r)`-ball. -/
theorem disjoint_balls_of_sep {E : Type*} [PseudoMetricSpace E] {x y : E} {r : ℝ}
    (hsep : 2 * r ≤ dist x y) :
    Disjoint (Metric.ball x r) (Metric.ball y r) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [Metric.mem_ball] at hzx hzy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at htri
  linarith

theorem ball_subset_enclosing_ball {E : Type*} [PseudoMetricSpace E] {o x : E} {R r : ℝ}
    (hR : dist x o ≤ R) :
    Metric.ball x r ⊆ Metric.ball o (R + r) := by
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  have htri : dist z o ≤ dist z x + dist x o := dist_triangle z x o
  linarith

end ProjectedPurification
