import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import ProjectedPurification.GainPurityStability

/-!
# ProjectedPurification.ScalingRegimes

Domain 6 of the formal verification suite for *Noise-Dependent Purification in Projected Quantum
Ensembles* (Appendix B, Theorem B.1):
1. Scale-invariant extremal gain range `[0, 2^m]`, exponential infidelity suppression on the
   maximal-gain subspace, and exact null-space dimension fraction `1 - 2⁻ᵐ`.
2. Global Haar branch-gain variance `V_Haar(n, m) = (2^m - 1) / (2^(n+m) + 1)` and tight
   two-sided exponential bounds.
3. Exact lightcone decoupling invariance under spectator-qubit factorization and exponential
   enhancement `V_Haar(n_eff, m) / V_Haar(n, m) ≥ 2^(n - n_eff - 1)` at finite circuit depth.
-/

namespace ProjectedPurification

open scoped BigOperators

/-- Exact global Haar branch-gain variance `V_Haar(n, m) = (2^m - 1) / (2^(n+m) + 1)`. -/
noncomputable def haarGainVariance (n m : ℕ) : ℝ :=
  ((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ (n + m) + 1)

/-- **Theorem B.1a (Scale-Invariant Singular-Value Gain Range)**:
For any angle weight `c = cos²θ ∈ [0, 1]`, the non-isometric gain `g = 2^m · c` spans `[0, 2^m]`,
independent of physical qubit count `n`. -/
theorem extremal_gain_range {m : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ (2 : ℝ) ^ m * c ∧ (2 : ℝ) ^ m * c ≤ (2 : ℝ) ^ m := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  constructor
  · exact mul_nonneg (le_of_lt hpow) hc0
  · calc (2 : ℝ) ^ m * c ≤ (2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left hc1 (le_of_lt hpow)
      _ = (2 : ℝ) ^ m := mul_one _

/-- **Theorem B.1b (Scale-Invariant Exponential Infidelity Suppression on `S_max`)**:
For any physical system size `n` (independent of `n`), states in the maximal-gain
subspace `g_s = 2^m` suppress pre-projection infidelity exponentially in compression depth `m`:
`1 - w(2^m, ε) ≤ (ε / (1 - ε)) · 2⁻ᵐ`. -/
theorem extremal_subspace_infidelity_exp {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - signalWeight ((2 : ℝ) ^ m) ε ≤ (ε / (1 - ε)) / (2 : ℝ) ^ m := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1ε_pos : 0 < 1 - ε := by linarith
  rw [one_sub_signalWeight (le_of_lt hpow_pos) hε0 hε1]
  have hden_ge : (1 - ε) * (2 : ℝ) ^ m ≤ (1 - ε) * (2 : ℝ) ^ m + ε := by linarith
  have h1 : ε / ((1 - ε) * (2 : ℝ) ^ m + ε) ≤ ε / ((1 - ε) * (2 : ℝ) ^ m) :=
    div_le_div_of_nonneg_left (le_of_lt hε0) (mul_pos h1ε_pos hpow_pos) hden_ge
  have hrew : ε / ((1 - ε) * (2 : ℝ) ^ m) = (ε / (1 - ε)) / (2 : ℝ) ^ m := by
    rw [div_div]
  linarith

/-- **Theorem B.1c (Scale-Invariant Null-Space Dimension Fraction)**:
The fraction of logical Hilbert-space dimensions lying strictly in `ker(V_s)` equals `1 - 2⁻ᵐ`,
strictly independent of `n`. -/
theorem null_space_dimension_fraction (n m : ℕ) :
    (((2 : ℝ) ^ (n + m) - (2 : ℝ) ^ n) / (2 : ℝ) ^ (n + m)) = 1 - 1 / (2 : ℝ) ^ m := by
  have hn : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [pow_add]
  field_simp [hn, hm]
  ring

/-- **Theorem B.1d (Positivity and Upper Exponential Decay of Global Haar Variance)**:
For `m ≥ 1`, `0 < V_Haar(n, m) < 2⁻ⁿ`. -/
theorem haarGainVariance_pos {n m : ℕ} (hm : 1 ≤ m) :
    0 < haarGainVariance n m := by
  unfold haarGainVariance
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using this
  have hnum : 0 < (2 : ℝ) ^ m - 1 := by linarith
  have hden : 0 < (2 : ℝ) ^ (n + m) + 1 := by positivity
  exact div_pos hnum hden

theorem haarGainVariance_lt_inv_pow (n m : ℕ) :
    haarGainVariance n m < 1 / (2 : ℝ) ^ n := by
  unfold haarGainVariance
  have hden : 0 < (2 : ℝ) ^ (n + m) + 1 := by positivity
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_lt_div_iff₀ hden hn, one_mul, pow_add]
  nlinarith

/-- **Theorem B.1e (Tight Lower Exponential Bound on Global Haar Variance)**:
For `m ≥ 1`, `1 / (2^(n+1) + 1) ≤ V_Haar(n, m)`. -/
theorem haarGainVariance_ge_lower {n m : ℕ} (hm : 1 ≤ m) :
    1 / ((2 : ℝ) ^ (n + 1) + 1) ≤ haarGainVariance n m := by
  unfold haarGainVariance
  have hden1 : 0 < (2 : ℝ) ^ (n + 1) + 1 := by positivity
  have hden2 : 0 < (2 : ℝ) ^ (n + m) + 1 := by positivity
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using this
  have hpow1 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by rw [pow_add, pow_one]
  have hpow2 : (2 : ℝ) ^ (n + m) = (2 : ℝ) ^ n * (2 : ℝ) ^ m := by rw [pow_add]
  rw [hpow1, hpow2]
  have hn : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  nlinarith

/-- **Theorem B.1f (Exact Lightcone Decoupling Invariance)**:
Whenever the state probabilities factorize across the backward lightcone register `A_in ⊗ P`
and decoupled spectator qubits `A_out` (`p(a_in, a_out, s) = q(a_in, s) · r(a_out)` with
`∑_{a_out} r(a_out) = 1`), the non-isometric branch gain `g_s` depends exclusively on the
lightcone subsystem `q` and is strictly invariant to adding arbitrarily many spectator qubits `A_out`. -/
theorem lightcone_decoupling_invariance {α β : Type*} [Fintype α] [Fintype β]
    (D_P : ℝ) (q : α → ℝ) (r : β → ℝ) (hr : ∑ b : β, r b = 1) :
    D_P * (∑ a : α, ∑ b : β, q a * r b) = D_P * (∑ a : α, q a) := by
  congr 1
  have hrow : ∀ a : α, ∑ b : β, q a * r b = q a := by
    intro a
    rw [← Finset.mul_sum, hr, mul_one]
  simp_rw [hrow]

/-- **Theorem B.1g (Exponential Enhancement of Lightcone Variance over Global Haar)**:
If only `n_eff < n` physical qubits lie inside the backward lightcone of `P`, then the
finite-depth lightcone variance exceeds the global Haar variance by at least `2^(n - n_eff - 1)`
(remaining `Θ(1)` as `n → ∞` at fixed depth). -/
theorem lightcone_variance_strict_dominance {n_eff n m : ℕ} (hlt : n_eff < n) (hm : 1 ≤ m) :
    haarGainVariance n m < haarGainVariance n_eff m := by
  unfold haarGainVariance
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using this
  have hnum : 0 < (2 : ℝ) ^ m - 1 := by linarith
  have hd1 : 0 < (2 : ℝ) ^ (n_eff + m) + 1 := by positivity
  have hd2 : 0 < (2 : ℝ) ^ (n + m) + 1 := by positivity
  have hpow_lt : (2 : ℝ) ^ (n_eff + m) < (2 : ℝ) ^ (n + m) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right hlt m)
  rw [div_lt_div_iff₀ hd2 hd1]
  nlinarith

theorem lightcone_variance_exp_ratio {n_eff n m : ℕ} (hle : n_eff + 1 ≤ n) (hm : 1 ≤ m) :
    (2 : ℝ) ^ (n - n_eff - 1) * haarGainVariance n m ≤ haarGainVariance n_eff m := by
  unfold haarGainVariance
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using this
  have hnum_nn : 0 ≤ (2 : ℝ) ^ m - 1 := by linarith
  have hd1 : 0 < (2 : ℝ) ^ (n_eff + m) + 1 := by positivity
  have hd2 : 0 < (2 : ℝ) ^ (n + m) + 1 := by positivity
  have hexp : n_eff + m + 1 + (n - n_eff - 1) = n + m := by omega
  have hpow_eq : (2 : ℝ) ^ (n + m) = (2 : ℝ) ^ (n_eff + m) * 2 * (2 : ℝ) ^ (n - n_eff - 1) := by
    rw [← hexp, pow_add, pow_add, pow_one]
  have hden_ineq : (2 : ℝ) ^ (n - n_eff - 1) * ((2 : ℝ) ^ (n_eff + m) + 1) ≤ (2 : ℝ) ^ (n + m) + 1 := by
    rw [hpow_eq]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n_eff + m) := one_le_pow₀ (by norm_num)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (n - n_eff - 1) := by positivity
    nlinarith
  have hrew : (2 : ℝ) ^ (n - n_eff - 1) * (((2 : ℝ) ^ m - 1) / ((2 : ℝ) ^ (n + m) + 1)) =
      ((2 : ℝ) ^ (n - n_eff - 1) * ((2 : ℝ) ^ m - 1)) / ((2 : ℝ) ^ (n + m) + 1) := by ring
  rw [hrew, div_le_div_iff₀ hd2 hd1]
  nlinarith

end ProjectedPurification
