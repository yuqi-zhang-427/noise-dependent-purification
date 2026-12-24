import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ProjectedPurification.WelchGeometry

/-!
# ProjectedPurification.EffectiveDepthMargin

Domain 5 of the formal verification suite for *Noise-Dependent Purification in Projected Quantum
Ensembles* (Appendix B, Theorems B.6 and B.7(3)):
1. Unequal-weight noisy Hilbert–Schmidt separation margin factorization.
2. Simplex separation upper bound, extinction threshold, and packing ceiling.
3. Strict unimodality and exact global maximum `x* = (1/λ) ln(1 + λ/Γ)` of the effective
   depth-dependent margin model `M(x) = P_post (1 - G_inf) exp(-Γ x) (1 - exp(-λ x))`.
4. Physical dimension lower bound `Tr(ρ²) ≥ 2⁻ⁿ` and Rényi-2 upper bound `S_2(ρ) ≤ n`.
-/

namespace ProjectedPurification

open scoped BigOperators

/-- **Theorem B.6a (Exact Noisy Hilbert–Schmidt Margin Factorization)**:
For two depolarized states with signal weights `w_x, w_y`, ideal squared overlap `G_xy`,
dimension `D`, and post-projection factor `P_post`, the half-squared Hilbert–Schmidt distance
equals `(P_post / 2) ((w_x - w_y)² + 2 w_x w_y (1 - G_xy) - (1 / D) (w_x - w_y)²)`. -/
theorem noisy_hs_margin_factorization (P_post D w_x w_y G_xy : ℝ) (hD : D ≠ 0) :
    let pur_x := P_post * ((1 / D) + (1 - 1 / D) * w_x ^ 2)
    let pur_y := P_post * ((1 / D) + (1 - 1 / D) * w_y ^ 2)
    let ov_xy := P_post * ((1 / D) + (w_x * w_y) * (G_xy - 1 / D))
    (pur_x + pur_y) / 2 - ov_xy =
      (P_post / 2) * ((w_x - w_y) ^ 2 + 2 * w_x * w_y * (1 - G_xy) - (1 / D) * (w_x - w_y) ^ 2) := by
  dsimp only
  field_simp [hD]
  ring

/-- Equal-gain specialization (`w_x = w_y = w`): exact `D`-independent factorization
`Δ_HS = P_post · w² · (1 - G_xy)`. -/
theorem noisy_hs_margin_equal_gain (P_post D w G_xy : ℝ) (hD : D ≠ 0) :
    let pur := P_post * ((1 / D) + (1 - 1 / D) * w ^ 2)
    let ov := P_post * ((1 / D) + w ^ 2 * (G_xy - 1 / D))
    pur - ov = P_post * w ^ 2 * (1 - G_xy) := by
  dsimp only
  field_simp [hD]
  ring

/-- **Theorem B.6b (Exact Simplex Separation Identity & Bound)**:
For any `M ≥ 2` real vectors `v : Fin M → Fin K → ℝ` lying inside the Euclidean ball of squared radius `R_sq`
with pairwise half-squared distance `≥ τ`, we have `τ ≤ (M / (M - 1)) · R_sq`. -/
theorem simplex_margin_upper_bound {M K : ℕ} (hM : 2 ≤ M)
    (v : Fin M → Fin K → ℝ) (R_sq τ : ℝ)
    (hrad : ∀ x : Fin M, ∑ k : Fin K, (v x k) ^ 2 ≤ R_sq)
    (hsep : ∀ x y : Fin M, x ≠ y → τ ≤ (1 / 2 : ℝ) * ∑ k : Fin K, (v x k - v y k) ^ 2) :
    τ ≤ ((M : ℝ) / ((M : ℝ) - 1)) * R_sq := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hM)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  -- Step 1: Lower bound the double sum ∑_x ∑_{y ≠ x} ‖v_x - v_y‖² ≥ 2 M (M - 1) τ
  have hlow : 2 * (M : ℝ) * ((M : ℝ) - 1) * τ ≤
      ∑ x : Fin M, ∑ y : Fin M, ∑ k : Fin K, (v x k - v y k) ^ 2 := by
    have hrow : ∀ x : Fin M, 2 * ((M : ℝ) - 1) * τ ≤
        ∑ y : Fin M, ∑ k : Fin K, (v x k - v y k) ^ 2 := by
      intro x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      have hdiag : ∑ k : Fin K, (v x k - v x k) ^ 2 = 0 := by simp
      rw [hdiag, zero_add]
      have hcard : ((Finset.univ.erase x : Finset (Fin M)).card : ℝ) = (M : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
        have hM1 : 1 ≤ M := le_trans (by norm_num) hM
        rw [Nat.cast_sub hM1, Nat.cast_one]
      calc 2 * ((M : ℝ) - 1) * τ
          = ((Finset.univ.erase x : Finset (Fin M)).card : ℝ) * (2 * τ) := by rw [hcard]; ring
        _ = ∑ _y ∈ Finset.univ.erase x, (2 * τ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Finset.univ.erase x, ∑ k : Fin K, (v x k - v y k) ^ 2 := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
            have hs := hsep x y hne
            linarith
    calc 2 * (M : ℝ) * ((M : ℝ) - 1) * τ
        = (M : ℝ) * (2 * ((M : ℝ) - 1) * τ) := by ring
      _ = ∑ _x : Fin M, (2 * ((M : ℝ) - 1) * τ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ x : Fin M, ∑ y : Fin M, ∑ k : Fin K, (v x k - v y k) ^ 2 :=
            Finset.sum_le_sum fun x _ => hrow x
  -- Step 2: Upper bound via coordinatewise `double_sum_sq_diff`:
  -- ∑_x ∑_y (v_x k - v_y k)² = 2 (M ∑_x (v_x k)² - (∑_x v_x k)²) ≤ 2 M ∑_x (v_x k)²
  have hup : ∑ x : Fin M, ∑ y : Fin M, ∑ k : Fin K, (v x k - v y k) ^ 2 ≤
      2 * (M : ℝ) ^ 2 * R_sq := by
    have hswap : ∑ x : Fin M, ∑ y : Fin M, ∑ k : Fin K, (v x k - v y k) ^ 2 =
        ∑ k : Fin K, ∑ x : Fin M, ∑ y : Fin M, (v x k - v y k) ^ 2 := by
      calc ∑ x : Fin M, ∑ y : Fin M, ∑ k : Fin K, (v x k - v y k) ^ 2
          = ∑ x : Fin M, ∑ k : Fin K, ∑ y : Fin M, (v x k - v y k) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ k : Fin K, ∑ x : Fin M, ∑ y : Fin M, (v x k - v y k) ^ 2 := Finset.sum_comm
    rw [hswap]
    have hcoord : ∀ k : Fin K,
        ∑ x : Fin M, ∑ y : Fin M, (v x k - v y k) ^ 2 ≤ 2 * (M : ℝ) * ∑ x : Fin M, (v x k) ^ 2 := by
      intro k
      have hd := double_sum_sq_diff (Finset.univ : Finset (Fin M)) (fun x => v x k)
      simp only [Finset.card_univ, Fintype.card_fin] at hd
      have hsq_nn : 0 ≤ (∑ x : Fin M, v x k) ^ 2 := sq_nonneg _
      linarith
    calc ∑ k : Fin K, ∑ x : Fin M, ∑ y : Fin M, (v x k - v y k) ^ 2
        ≤ ∑ k : Fin K, (2 * (M : ℝ) * ∑ x : Fin M, (v x k) ^ 2) :=
            Finset.sum_le_sum fun k _ => hcoord k
      _ = 2 * (M : ℝ) * ∑ k : Fin K, ∑ x : Fin M, (v x k) ^ 2 := by rw [← Finset.mul_sum]
      _ = 2 * (M : ℝ) * ∑ x : Fin M, ∑ k : Fin K, (v x k) ^ 2 := by rw [Finset.sum_comm]
      _ ≤ 2 * (M : ℝ) * ∑ _x : Fin M, R_sq := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hrad x) (by linarith)
      _ = 2 * (M : ℝ) ^ 2 * R_sq := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcomb : 2 * (M : ℝ) * ((M : ℝ) - 1) * τ ≤ 2 * (M : ℝ) ^ 2 * R_sq := le_trans hlow hup
  have : ((M : ℝ) / ((M : ℝ) - 1)) * R_sq = ((M : ℝ) * R_sq) / ((M : ℝ) - 1) := by ring
  rw [this, le_div_iff₀ hM1_pos]
  nlinarith

/-- **Theorem B.6c (Hard Noise Extinction Threshold)**:
If the required separation threshold satisfies `τ > 2 · R_sq` (`R_sq = P_max - 1/D_A`),
then no two states (`M ≥ 2`) can be separated by `τ`. -/
theorem noise_extinction_threshold {M K : ℕ} (hM : 2 ≤ M)
    (v : Fin M → Fin K → ℝ) (R_sq τ : ℝ)
    (hR : 0 ≤ R_sq)
    (hrad : ∀ x : Fin M, ∑ k : Fin K, (v x k) ^ 2 ≤ R_sq)
    (hsep : ∀ x y : Fin M, x ≠ y → τ ≤ (1 / 2 : ℝ) * ∑ k : Fin K, (v x k - v y k) ^ 2)
    (hext : 2 * R_sq < τ) : False := by
  have hb := simplex_margin_upper_bound hM v R_sq τ hrad hsep
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hratio : (M : ℝ) / ((M : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hM1_pos]; linarith
  have hle : ((M : ℝ) / ((M : ℝ) - 1)) * R_sq ≤ 2 * R_sq :=
    mul_le_mul_of_nonneg_right hratio hR
  linarith

/-- **Theorem B.6d (Exact Simplex Capacity Ceiling)**:
Whenever `R_sq < τ`, the number of `τ`-separated states is strictly bounded by `M ≤ τ / (τ - R_sq)`. -/
theorem simplex_capacity_ceiling {M K : ℕ} (hM : 2 ≤ M)
    (v : Fin M → Fin K → ℝ) (R_sq τ : ℝ)
    (hrad : ∀ x : Fin M, ∑ k : Fin K, (v x k) ^ 2 ≤ R_sq)
    (hsep : ∀ x y : Fin M, x ≠ y → τ ≤ (1 / 2 : ℝ) * ∑ k : Fin K, (v x k - v y k) ^ 2)
    (hgap : R_sq < τ) :
    (M : ℝ) ≤ τ / (τ - R_sq) := by
  have hb := simplex_margin_upper_bound hM v R_sq τ hrad hsep
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hgap_pos : 0 < τ - R_sq := by linarith
  rw [le_div_iff₀ hgap_pos]
  have hmul : τ * ((M : ℝ) - 1) ≤ (M : ℝ) * R_sq := by
    have h1 : ((M : ℝ) / ((M : ℝ) - 1)) * R_sq = ((M : ℝ) * R_sq) / ((M : ℝ) - 1) := by ring
    rw [h1, le_div_iff₀ hM1_pos] at hb
    exact hb
  linarith

/-! ### Theorem B.6 — Effective Unimodal Optimal Depth `d*` -/

/-- Effective noisy worst-case Hilbert–Schmidt margin as a function of depth offset `x = d - d_0 ≥ 0`:
`M(x) = P_post · (1 - G_inf) · exp(-Γ x) · (1 - exp(-λ x))`. -/
noncomputable def effectiveDepthMargin (P_post G_inf Γ lam x : ℝ) : ℝ :=
  P_post * (1 - G_inf) * Real.exp (-Γ * x) * (1 - Real.exp (-lam * x))

/-- Closed-form effective optimal depth offset `x* = (1/λ) ln(1 + λ/Γ)`. -/
noncomputable def optimalDepthOffset (Γ lam : ℝ) : ℝ :=
  (1 / lam) * Real.log (1 + lam / Γ)

/-- Closed-form effective model peak height. -/
noncomputable def optimalDepthPeak (P_post G_inf Γ lam : ℝ) : ℝ :=
  P_post * (1 - G_inf) * (lam / (lam + Γ)) * (Γ / (lam + Γ)) ^ (Γ / lam)

/-- Boundary collapse at `x = 0` (`d = d_0`). -/
theorem effectiveDepthMargin_at_zero (P_post G_inf Γ lam : ℝ) :
    effectiveDepthMargin P_post G_inf Γ lam 0 = 0 := by
  unfold effectiveDepthMargin
  simp

/-- Positivity of `x* = (1/λ) ln(1 + λ/Γ) > 0` for `Γ, λ > 0`. -/
theorem optimalDepthOffset_pos {Γ lam : ℝ} (hΓ : 0 < Γ) (hlam : 0 < lam) :
    0 < optimalDepthOffset Γ lam := by
  unfold optimalDepthOffset
  have hgt : 1 < 1 + lam / Γ := by
    have : 0 < lam / Γ := div_pos hlam hΓ
    linarith
  exact mul_pos (one_div_pos.mpr hlam) (Real.log_pos hgt)

/-- Helper: `(Γ / lam) / (Γ / lam + 1) = Γ / (lam + Γ)`. -/
lemma ratio_div_add_one {Γ lam : ℝ} (hlam : 0 < lam) :
    (Γ / lam) / (Γ / lam + 1) = Γ / (lam + Γ) := by
  have h1 : Γ / lam + 1 = (Γ + lam) / lam := by field_simp [ne_of_gt hlam]
  rw [h1, div_div_div_cancel_right₀ (ne_of_gt hlam), add_comm]

/-- Helper: `exp(-Γ x) = (exp(-lam x))^(Γ / lam)`. -/
lemma exp_neg_Gamma_eq_rpow {Γ lam x : ℝ} (hlam : 0 < lam) :
    Real.exp (-Γ * x) = (Real.exp (-lam * x)) ^ (Γ / lam) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  field_simp [ne_of_gt hlam]
  ring

/-- Exact evaluation of `exp(-λ x*) = Γ / (λ + Γ)`. -/
lemma exp_neg_lam_xstar {Γ lam : ℝ} (hΓ : 0 < Γ) (hlam : 0 < lam) :
    Real.exp (-lam * optimalDepthOffset Γ lam) = Γ / (lam + Γ) := by
  unfold optimalDepthOffset
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have h1 : -lam * ((1 / lam) * Real.log (1 + lam / Γ)) = -Real.log (1 + lam / Γ) := by
    field_simp [hlam_ne]
    ring
  rw [h1, Real.exp_neg, Real.exp_log (by positivity)]
  have hΓ_ne : Γ ≠ 0 := ne_of_gt hΓ
  have hsum_ne : lam + Γ ≠ 0 := by linarith
  field_simp [hΓ_ne, hsum_ne]
  ring

/-- Exact evaluation of `exp(-Γ x*) = (Γ / (λ + Γ))^(Γ / λ)`. -/
lemma exp_neg_Gamma_xstar {Γ lam : ℝ} (hΓ : 0 < Γ) (hlam : 0 < lam) :
    Real.exp (-Γ * optimalDepthOffset Γ lam) = (Γ / (lam + Γ)) ^ (Γ / lam) := by
  rw [exp_neg_Gamma_eq_rpow hlam, exp_neg_lam_xstar hΓ hlam]

/-- **Theorem B.6e (Exact Peak Value Formula)**:
`effectiveDepthMargin P_post G_inf Γ lam (x*) = P_post (1 - G_inf) (λ/(λ+Γ)) (Γ/(λ+Γ))^(Γ/λ)`. -/
theorem effectiveDepthMargin_at_xstar {P_post G_inf Γ lam : ℝ} (hΓ : 0 < Γ) (hlam : 0 < lam) :
    effectiveDepthMargin P_post G_inf Γ lam (optimalDepthOffset Γ lam) =
      optimalDepthPeak P_post G_inf Γ lam := by
  unfold effectiveDepthMargin optimalDepthPeak
  rw [exp_neg_Gamma_xstar hΓ hlam, exp_neg_lam_xstar hΓ hlam]
  have h1 : 1 - Γ / (lam + Γ) = lam / (lam + Γ) := by
    have hsum_ne : lam + Γ ≠ 0 := by linarith
    field_simp [hsum_ne]
  rw [h1]
  ring

/-- Core kernel `u^a (1 - u)` achieves its unique strict global maximum on `(0, 1)` at `u* = a / (a + 1)`. -/
lemma kernel_lt_peak_of_ne {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1)
    (hne : u ≠ a / (a + 1)) :
    u ^ a * (1 - u) < (a / (a + 1)) ^ a * (1 - a / (a + 1)) := by
  set ustar := a / (a + 1)
  have ha1_pos : 0 < a + 1 := by linarith
  have hus0 : 0 < ustar := div_pos ha ha1_pos
  have h1mus : 1 - ustar = 1 / (a + 1) := by
    change 1 - a / (a + 1) = 1 / (a + 1)
    field_simp [ne_of_gt ha1_pos]
  have h1mus_pos : 0 < 1 - ustar := by rw [h1mus]; exact one_div_pos.mpr ha1_pos
  have h1mu_pos : 0 < 1 - u := by linarith
  have hratio1_pos : 0 < u / ustar := div_pos hu0 hus0
  have hratio2_pos : 0 < (1 - u) / (1 - ustar) := div_pos h1mu_pos h1mus_pos
  have hratio1_ne : u / ustar ≠ 1 := by
    intro heq
    exact hne ((div_eq_one_iff_eq (ne_of_gt hus0)).mp heq)
  -- Strict tangent bound on log: log(r) < r - 1 for r > 0, r ≠ 1
  have hlog1 : Real.log (u / ustar) < u / ustar - 1 :=
    Real.log_lt_sub_one_of_pos hratio1_pos hratio1_ne
  have hlog2 : Real.log ((1 - u) / (1 - ustar)) ≤ (1 - u) / (1 - ustar) - 1 :=
    Real.log_le_sub_one_of_pos hratio2_pos
  have hsum_zero : a * (u / ustar - 1) + ((1 - u) / (1 - ustar) - 1) = 0 := by
    rw [h1mus]
    change a * (u / (a / (a + 1)) - 1) + ((1 - u) / (1 / (a + 1)) - 1) = 0
    field_simp [ne_of_gt ha, ne_of_gt ha1_pos]
    ring
  have hlog_lt : a * Real.log (u / ustar) + Real.log ((1 - u) / (1 - ustar)) < 0 := by
    have hm1 : a * Real.log (u / ustar) < a * (u / ustar - 1) := mul_lt_mul_of_pos_left hlog1 ha
    linarith
  have hcomb : Real.log (u ^ a * (1 - u)) < Real.log (ustar ^ a * (1 - ustar)) := by
    have hL : Real.log (u ^ a * (1 - u)) = a * Real.log u + Real.log (1 - u) := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hu0 a)) (ne_of_gt h1mu_pos),
          Real.log_rpow hu0]
    have hR : Real.log (ustar ^ a * (1 - ustar)) = a * Real.log ustar + Real.log (1 - ustar) := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hus0 a)) (ne_of_gt h1mus_pos),
          Real.log_rpow hus0]
    rw [hL, hR]
    rw [Real.log_div (ne_of_gt hu0) (ne_of_gt hus0),
        Real.log_div (ne_of_gt h1mu_pos) (ne_of_gt h1mus_pos)] at hlog_lt
    linarith
  exact (Real.log_lt_log_iff (mul_pos (Real.rpow_pos_of_pos hu0 a) h1mu_pos)
    (mul_pos (Real.rpow_pos_of_pos hus0 a) h1mus_pos)).mp hcomb

/-- **Theorem B.6f (Strict Unique Global Maximum at Optimal Depth `d*`)**:
For all `x ≥ 0` with `x ≠ x*`, `effectiveDepthMargin ... x < effectiveDepthMargin ... x*`. -/
theorem effectiveDepthMargin_lt_peak_of_ne {P_post G_inf Γ lam x : ℝ}
    (hP : 0 < P_post) (hG : G_inf < 1) (hΓ : 0 < Γ) (hlam : 0 < lam)
    (hx : 0 ≤ x) (hne : x ≠ optimalDepthOffset Γ lam) :
    effectiveDepthMargin P_post G_inf Γ lam x <
      effectiveDepthMargin P_post G_inf Γ lam (optimalDepthOffset Γ lam) := by
  have hpref : 0 < P_post * (1 - G_inf) := mul_pos hP (by linarith)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [effectiveDepthMargin_at_zero, effectiveDepthMargin_at_xstar hΓ hlam]
    unfold optimalDepthPeak
    have h1 : 0 < lam / (lam + Γ) := div_pos hlam (by linarith)
    have h2 : 0 < (Γ / (lam + Γ)) ^ (Γ / lam) := Real.rpow_pos_of_pos (div_pos hΓ (by linarith)) _
    positivity
  · set a := Γ / lam
    set u := Real.exp (-lam * x)
    have ha_pos : 0 < a := div_pos hΓ hlam
    have hu0 : 0 < u := Real.exp_pos _
    have hu1 : u < 1 := by
      change Real.exp (-lam * x) < 1
      rw [Real.exp_lt_one_iff]
      nlinarith
    have hne_u : u ≠ a / (a + 1) := by
      intro heq
      have hrat : a / (a + 1) = Γ / (lam + Γ) := ratio_div_add_one hlam
      rw [hrat, ← exp_neg_lam_xstar hΓ hlam] at heq
      have hinj := Real.exp_injective heq
      apply hne
      nlinarith
    have hlt := kernel_lt_peak_of_ne ha_pos hu0 hu1 hne_u
    have hlhs : Real.exp (-Γ * x) * (1 - Real.exp (-lam * x)) = u ^ a * (1 - u) := by
      rw [exp_neg_Gamma_eq_rpow hlam]
    have hrhs : Real.exp (-Γ * optimalDepthOffset Γ lam) *
        (1 - Real.exp (-lam * optimalDepthOffset Γ lam)) =
        (a / (a + 1)) ^ a * (1 - a / (a + 1)) := by
      rw [exp_neg_Gamma_xstar hΓ hlam, exp_neg_lam_xstar hΓ hlam, ratio_div_add_one hlam]
    unfold effectiveDepthMargin
    calc P_post * (1 - G_inf) * Real.exp (-Γ * x) * (1 - Real.exp (-lam * x))
        = (P_post * (1 - G_inf)) * (Real.exp (-Γ * x) * (1 - Real.exp (-lam * x))) := by ring
      _ = (P_post * (1 - G_inf)) * (u ^ a * (1 - u)) := by rw [hlhs]
      _ < (P_post * (1 - G_inf)) * ((a / (a + 1)) ^ a * (1 - a / (a + 1))) :=
            mul_lt_mul_of_pos_left hlt hpref
      _ = (P_post * (1 - G_inf)) * (Real.exp (-Γ * optimalDepthOffset Γ lam) *
            (1 - Real.exp (-lam * optimalDepthOffset Γ lam))) := by rw [hrhs]
      _ = P_post * (1 - G_inf) * Real.exp (-Γ * optimalDepthOffset Γ lam) *
            (1 - Real.exp (-lam * optimalDepthOffset Γ lam)) := by ring

/-- **Theorem B.6g (Global Upper Bound)**:
For all `x ≥ 0`, `effectiveDepthMargin P_post G_inf Γ lam x ≤ optimalDepthPeak P_post G_inf Γ lam`. -/
theorem effectiveDepthMargin_le_peak {P_post G_inf Γ lam x : ℝ}
    (hP : 0 < P_post) (hG : G_inf < 1) (hΓ : 0 < Γ) (hlam : 0 < lam) (hx : 0 ≤ x) :
    effectiveDepthMargin P_post G_inf Γ lam x ≤ optimalDepthPeak P_post G_inf Γ lam := by
  rw [← effectiveDepthMargin_at_xstar hΓ hlam]
  by_cases h : x = optimalDepthOffset Γ lam
  · rw [h]
  · exact le_of_lt (effectiveDepthMargin_lt_peak_of_ne hP hG hΓ hlam hx h)

/-- Helper: strict monotonicity of `u ↦ u^a (1 - u)` on `(0, a/(a+1)]` and strict antitonicity on `[a/(a+1), 1)`. -/
lemma kernel_strictMono_left {a u₁ u₂ : ℝ} (ha : 0 < a) (hu1 : 0 < u₁) (hlt : u₁ < u₂)
    (hu2 : u₂ ≤ a / (a + 1)) :
    u₁ ^ a * (1 - u₁) < u₂ ^ a * (1 - u₂) := by
  have ha1_pos : 0 < a + 1 := by linarith
  have h1mu1 : 0 < 1 - u₁ := by
    have : a / (a + 1) < 1 := (div_lt_one ha1_pos).mpr (by linarith)
    linarith
  have h1mu2 : 0 < 1 - u₂ := by
    have : a / (a + 1) < 1 := (div_lt_one ha1_pos).mpr (by linarith)
    linarith
  have hlog : a * Real.log (u₁ / u₂) + Real.log ((1 - u₁) / (1 - u₂)) < 0 := by
    have hr1_pos : 0 < u₁ / u₂ := div_pos hu1 (lt_trans hu1 hlt)
    have hr2_pos : 0 < (1 - u₁) / (1 - u₂) := div_pos h1mu1 h1mu2
    have hr1_ne : u₁ / u₂ ≠ 1 := ne_of_lt ((div_lt_one (lt_trans hu1 hlt)).mpr hlt)
    have hl1 : Real.log (u₁ / u₂) < u₁ / u₂ - 1 := Real.log_lt_sub_one_of_pos hr1_pos hr1_ne
    have hl2 : Real.log ((1 - u₁) / (1 - u₂)) ≤ (1 - u₁) / (1 - u₂) - 1 :=
      Real.log_le_sub_one_of_pos hr2_pos
    have hm1 : a * Real.log (u₁ / u₂) < a * (u₁ / u₂ - 1) := mul_lt_mul_of_pos_left hl1 ha
    have hsum_le : a * (u₁ / u₂ - 1) + ((1 - u₁) / (1 - u₂) - 1) ≤ 0 := by
      have hu2_pos : 0 < u₂ := lt_trans hu1 hlt
      have hident : a * (u₁ / u₂ - 1) + ((1 - u₁) / (1 - u₂) - 1) =
          (u₂ - u₁) * ((a + 1) * u₂ - a) / (u₂ * (1 - u₂)) := by
        field_simp [ne_of_gt hu2_pos, ne_of_gt h1mu2]
        ring
      rw [hident]
      have hnum_le : (u₂ - u₁) * ((a + 1) * u₂ - a) ≤ 0 := by
        have hA : 0 < u₂ - u₁ := by linarith
        have hB : (a + 1) * u₂ - a ≤ 0 := by
          have := (le_div_iff₀ ha1_pos).mp hu2
          linarith
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum_le (le_of_lt (mul_pos hu2_pos h1mu2))
    linarith
  have hcomb : Real.log (u₁ ^ a * (1 - u₁)) < Real.log (u₂ ^ a * (1 - u₂)) := by
    have hL : Real.log (u₁ ^ a * (1 - u₁)) = a * Real.log u₁ + Real.log (1 - u₁) := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hu1 a)) (ne_of_gt h1mu1), Real.log_rpow hu1]
    have hR : Real.log (u₂ ^ a * (1 - u₂)) = a * Real.log u₂ + Real.log (1 - u₂) := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (lt_trans hu1 hlt) a)) (ne_of_gt h1mu2),
          Real.log_rpow (lt_trans hu1 hlt)]
    rw [hL, hR]
    rw [Real.log_div (ne_of_gt hu1) (ne_of_gt (lt_trans hu1 hlt)),
        Real.log_div (ne_of_gt h1mu1) (ne_of_gt h1mu2)] at hlog
    linarith
  exact (Real.log_lt_log_iff (mul_pos (Real.rpow_pos_of_pos hu1 a) h1mu1)
    (mul_pos (Real.rpow_pos_of_pos (lt_trans hu1 hlt) a) h1mu2)).mp hcomb

lemma kernel_strictAnti_right {a u₁ u₂ : ℝ} (ha : 0 < a) (hu1 : a / (a + 1) ≤ u₁)
    (hlt : u₁ < u₂) (hu2 : u₂ < 1) :
    u₂ ^ a * (1 - u₂) < u₁ ^ a * (1 - u₁) := by
  have ha1_pos : 0 < a + 1 := by linarith
  have hu1_pos : 0 < u₁ := lt_of_lt_of_le (div_pos ha ha1_pos) hu1
  have hu2_pos : 0 < u₂ := lt_trans hu1_pos hlt
  have h1mu1 : 0 < 1 - u₁ := by linarith
  have h1mu2 : 0 < 1 - u₂ := by linarith
  have hlog : a * Real.log (u₂ / u₁) + Real.log ((1 - u₂) / (1 - u₁)) < 0 := by
    have hr1_pos : 0 < u₂ / u₁ := div_pos hu2_pos hu1_pos
    have hr2_pos : 0 < (1 - u₂) / (1 - u₁) := div_pos h1mu2 h1mu1
    have hr1_ne : u₂ / u₁ ≠ 1 := ne_of_gt ((one_lt_div hu1_pos).mpr hlt)
    have hl1 : Real.log (u₂ / u₁) < u₂ / u₁ - 1 := Real.log_lt_sub_one_of_pos hr1_pos hr1_ne
    have hl2 : Real.log ((1 - u₂) / (1 - u₁)) ≤ (1 - u₂) / (1 - u₁) - 1 :=
      Real.log_le_sub_one_of_pos hr2_pos
    have hm1 : a * Real.log (u₂ / u₁) < a * (u₂ / u₁ - 1) := mul_lt_mul_of_pos_left hl1 ha
    have hsum_le : a * (u₂ / u₁ - 1) + ((1 - u₂) / (1 - u₁) - 1) ≤ 0 := by
      have hident : a * (u₂ / u₁ - 1) + ((1 - u₂) / (1 - u₁) - 1) =
          (u₂ - u₁) * (a - (a + 1) * u₁) / (u₁ * (1 - u₁)) := by
        field_simp [ne_of_gt hu1_pos, ne_of_gt h1mu1]
        ring
      rw [hident]
      have hnum_le : (u₂ - u₁) * (a - (a + 1) * u₁) ≤ 0 := by
        have hA : 0 < u₂ - u₁ := by linarith
        have hB : a - (a + 1) * u₁ ≤ 0 := by
          have := (div_le_iff₀ ha1_pos).mp hu1
          linarith
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg hnum_le (le_of_lt (mul_pos hu1_pos h1mu1))
    linarith
  have hcomb : Real.log (u₂ ^ a * (1 - u₂)) < Real.log (u₁ ^ a * (1 - u₁)) := by
    have hL : Real.log (u₂ ^ a * (1 - u₂)) = a * Real.log u₂ + Real.log (1 - u₂) := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hu2_pos a)) (ne_of_gt h1mu2), Real.log_rpow hu2_pos]
    have hR : Real.log (u₁ ^ a * (1 - u₁)) = a * Real.log u₁ + Real.log (1 - u₁) := by
      rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hu1_pos a)) (ne_of_gt h1mu1), Real.log_rpow hu1_pos]
    rw [hL, hR]
    rw [Real.log_div (ne_of_gt hu2_pos) (ne_of_gt hu1_pos),
        Real.log_div (ne_of_gt h1mu2) (ne_of_gt h1mu1)] at hlog
    linarith
  exact (Real.log_lt_log_iff (mul_pos (Real.rpow_pos_of_pos hu2_pos a) h1mu2)
    (mul_pos (Real.rpow_pos_of_pos hu1_pos a) h1mu1)).mp hcomb

/-- **Theorem B.6h (Strict Rise before Optimal Depth `d*`)**:
For `0 ≤ x₁ < x₂ ≤ x*`, `effectiveDepthMargin ... x₁ < effectiveDepthMargin ... x₂`. -/
theorem effectiveDepthMargin_strictMono_left {P_post G_inf Γ lam x₁ x₂ : ℝ}
    (hP : 0 < P_post) (hG : G_inf < 1) (hΓ : 0 < Γ) (hlam : 0 < lam)
    (hx1 : 0 ≤ x₁) (hlt : x₁ < x₂) (hx2 : x₂ ≤ optimalDepthOffset Γ lam) :
    effectiveDepthMargin P_post G_inf Γ lam x₁ < effectiveDepthMargin P_post G_inf Γ lam x₂ := by
  have hpref : 0 < P_post * (1 - G_inf) := mul_pos hP (by linarith)
  rcases eq_or_lt_of_le hx1 with rfl | hx1_pos
  · rw [effectiveDepthMargin_at_zero]
    unfold effectiveDepthMargin
    have h1 : 0 < Real.exp (-Γ * x₂) := Real.exp_pos _
    have h2 : 0 < 1 - Real.exp (-lam * x₂) := by
      have : Real.exp (-lam * x₂) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    positivity
  · set a := Γ / lam
    set u₁ := Real.exp (-lam * x₂)
    set u₂ := Real.exp (-lam * x₁)
    have hrat : a / (a + 1) = Γ / (lam + Γ) := ratio_div_add_one hlam
    have hu1_ge : a / (a + 1) ≤ u₁ := by
      rw [hrat, ← exp_neg_lam_xstar hΓ hlam]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hu_lt : u₁ < u₂ := Real.exp_lt_exp.mpr (by nlinarith)
    have hu2_lt1 : u₂ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hk := kernel_strictAnti_right (div_pos hΓ hlam) hu1_ge hu_lt hu2_lt1
    have hl1 : Real.exp (-Γ * x₁) * (1 - Real.exp (-lam * x₁)) = u₂ ^ a * (1 - u₂) := by
      rw [exp_neg_Gamma_eq_rpow hlam]
    have hl2 : Real.exp (-Γ * x₂) * (1 - Real.exp (-lam * x₂)) = u₁ ^ a * (1 - u₁) := by
      rw [exp_neg_Gamma_eq_rpow hlam]
    unfold effectiveDepthMargin
    calc P_post * (1 - G_inf) * Real.exp (-Γ * x₁) * (1 - Real.exp (-lam * x₁))
        = (P_post * (1 - G_inf)) * (u₂ ^ a * (1 - u₂)) := by rw [← hl1]; ring
      _ < (P_post * (1 - G_inf)) * (u₁ ^ a * (1 - u₁)) := mul_lt_mul_of_pos_left hk hpref
      _ = P_post * (1 - G_inf) * Real.exp (-Γ * x₂) * (1 - Real.exp (-lam * x₂)) := by rw [← hl2]; ring

/-- **Theorem B.6i (Strict Decay beyond Optimal Depth `d*`)**:
For `x* ≤ x₁ < x₂`, `effectiveDepthMargin ... x₂ < effectiveDepthMargin ... x₁`. -/
theorem effectiveDepthMargin_strictAnti_right {P_post G_inf Γ lam x₁ x₂ : ℝ}
    (hP : 0 < P_post) (hG : G_inf < 1) (hΓ : 0 < Γ) (hlam : 0 < lam)
    (hx1 : optimalDepthOffset Γ lam ≤ x₁) (hlt : x₁ < x₂) :
    effectiveDepthMargin P_post G_inf Γ lam x₂ < effectiveDepthMargin P_post G_inf Γ lam x₁ := by
  have hpref : 0 < P_post * (1 - G_inf) := mul_pos hP (by linarith)
  set a := Γ / lam
  set u₁ := Real.exp (-lam * x₂)
  set u₂ := Real.exp (-lam * x₁)
  have hrat : a / (a + 1) = Γ / (lam + Γ) := ratio_div_add_one hlam
  have hu2_le : u₂ ≤ a / (a + 1) := by
    rw [hrat, ← exp_neg_lam_xstar hΓ hlam]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hu_lt : u₁ < u₂ := Real.exp_lt_exp.mpr (by nlinarith)
  have hk := kernel_strictMono_left (div_pos hΓ hlam) (Real.exp_pos _) hu_lt hu2_le
  have hl1 : Real.exp (-Γ * x₁) * (1 - Real.exp (-lam * x₁)) = u₂ ^ a * (1 - u₂) := by
    rw [exp_neg_Gamma_eq_rpow hlam]
  have hl2 : Real.exp (-Γ * x₂) * (1 - Real.exp (-lam * x₂)) = u₁ ^ a * (1 - u₁) := by
    rw [exp_neg_Gamma_eq_rpow hlam]
  unfold effectiveDepthMargin
  calc P_post * (1 - G_inf) * Real.exp (-Γ * x₂) * (1 - Real.exp (-lam * x₂))
      = (P_post * (1 - G_inf)) * (u₁ ^ a * (1 - u₁)) := by rw [← hl2]; ring
    _ < (P_post * (1 - G_inf)) * (u₂ ^ a * (1 - u₂)) := mul_lt_mul_of_pos_left hk hpref
    _ = P_post * (1 - G_inf) * Real.exp (-Γ * x₁) * (1 - Real.exp (-lam * x₁)) := by rw [← hl1]; ring

/-! ### Theorem B.7(3) — Physical Dimension Bound (`S_2 ≤ n`) -/

/-- Rényi-2 entropy in bits: `S_2(λ) = -log₂(∑ λ_i²)`. -/
noncomputable def renyi2Bits {D : ℕ} (lam : Fin D → ℝ) : ℝ :=
  -Real.log (∑ i : Fin D, (lam i) ^ 2) / Real.log 2

/-- **Theorem B.7(3)a (Physical Purity Lower Bound)**:
For any density matrix on `n` physical qubits (`D = 2^n`), `Tr(ρ²) ≥ 2⁻ⁿ`. -/
theorem physical_purity_lower_bound (n : ℕ) (lam : Fin (2 ^ n) → ℝ)
    (htr : ∑ i : Fin (2 ^ n), lam i = 1) :
    (1 : ℝ) / ((2 : ℝ) ^ n) ≤ ∑ i : Fin (2 ^ n), (lam i) ^ 2 := by
  have hcs := cauchy_schwarz_sum_sq (Finset.univ : Finset (Fin (2 ^ n))) lam
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hcs
  rw [htr, one_pow] at hcs
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hpow_pos]
  linarith

/-- **Theorem B.7(3)b (Physical Dimension Bound `S_2 ≤ n`)**:
Regardless of logical Hilbert-space overloading `m`, physical Rényi-2 entropy
on `n` physical qubits cannot exceed `n` bits. -/
theorem physical_renyi2_upper_bound (n : ℕ) (lam : Fin (2 ^ n) → ℝ)
    (htr : ∑ i : Fin (2 ^ n), lam i = 1) :
    renyi2Bits lam ≤ (n : ℝ) := by
  unfold renyi2Bits
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpur_ge := physical_purity_lower_bound n lam htr
  have hpur_pos : 0 < ∑ i : Fin (2 ^ n), (lam i) ^ 2 :=
    lt_of_lt_of_le (one_div_pos.mpr hpow_pos) hpur_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log (1 / (2 : ℝ) ^ n) ≤ Real.log (∑ i : Fin (2 ^ n), (lam i) ^ 2) :=
    Real.log_le_log (one_div_pos.mpr hpow_pos) hpur_ge
  have hlog_val : Real.log (1 / (2 : ℝ) ^ n) = -(n : ℝ) * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_pow]
    ring
  rw [hlog_val] at hlog_ge
  rw [div_le_iff₀ hlog2_pos]
  linarith

end ProjectedPurification
