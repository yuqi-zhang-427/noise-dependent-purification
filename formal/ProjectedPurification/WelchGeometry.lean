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

/-!
# ProjectedPurification.WelchGeometry

Domain 1 of the formal verification suite for *Noise-Dependent Purification in Projected Quantum
Ensembles* (Appendix B, Theorems B.4 and B.5):
1. Finite Cauchy–Schwarz inequality and exact equality characterization.
2. Unweighted Welch lower bound and tight-frame equality condition.
3. Exact per-branch weighted overlap–gain conservation and input–output double-averaged duality.
4. Overlap localization ratio ordering and binary-overlap collision inevitability.
-/

namespace ProjectedPurification

open scoped BigOperators

/-- First-principles finite Cauchy–Schwarz identity:
`2 * (|s| * ∑ f_i² - (∑ f_i)²) = ∑_{i, j ∈ s} (f_i - f_j)²`. -/
lemma double_sum_sq_diff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
  have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
    intro i _
    have hexp : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hcross : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h2 : ∀ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = (2 * ∑ j ∈ s, f j) * f i := by
      intro i _; ring
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    ring
  rw [hcross]
  ring

/-- Finite Cauchy–Schwarz inequality: `(∑_{i ∈ s} f_i)² ≤ |s| · ∑_{i ∈ s} f_i²`. -/
theorem cauchy_schwarz_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [double_sum_sq_diff] at hnn
  linarith

/-- Exact equality characterization for finite Cauchy–Schwarz: equality holds iff `f` is constant on `s`. -/
theorem cauchy_schwarz_sum_sq_eq_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) ↔
      ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
  constructor
  · intro heq
    have hzero : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 0 := by
      rw [double_sum_sq_diff, heq]; ring
    intro i hi j hj
    have houter : ∑ j' ∈ s, (f i - f j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _)).mp
        hzero i hi
    have hinner : (f i - f j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg _)).mp houter j hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  · intro hconst
    have hzero : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        rw [hconst i hi j hj, sub_self, zero_pow two_ne_zero]
    rw [double_sum_sq_diff] at hzero
    linarith

/-- Off-diagonal average squared overlap for `M` states with Gram overlap matrix `G`. -/
noncomputable def meanOffDiagOverlap (M : ℕ) (G : Fin M → Fin M → ℝ) : ℝ :=
  (∑ x : Fin M, ∑ y ∈ Finset.univ.erase x, G x y) / ((M : ℝ) * ((M : ℝ) - 1))

/-- Welch lower bound for `M` unit vectors in dimension `D`. -/
noncomputable def welchFloor (D M : ℝ) : ℝ :=
  (M - D) / (D * (M - 1))

/-- Decomposition of full Gram sum into diagonal `M` plus off-diagonal sum when `G x x = 1`. -/
lemma gram_sum_split (M : ℕ) (G : Fin M → Fin M → ℝ) (hdiag : ∀ x : Fin M, G x x = 1) :
    ∑ x : Fin M, ∑ y : Fin M, G x y =
      (M : ℝ) + ∑ x : Fin M, ∑ y ∈ Finset.univ.erase x, G x y := by
  have hrow : ∀ x : Fin M, ∑ y : Fin M, G x y = 1 + ∑ y ∈ Finset.univ.erase x, G x y := by
    intro x
    rw [← Finset.add_sum_erase Finset.univ (fun y => G x y) (Finset.mem_univ x), hdiag x]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Theorem B.4a (Universal Welch Lower Bound)**:
If the frame operator `S` in dimension `D` has eigenvalues `lam : Fin D → ℝ` summing to `M`,
and `∑_{x,y} G_{xy} = ∑_k lam_k²` with `G_{xx} = 1`, then `meanOffDiagOverlap M G ≥ (M - D)/(D(M - 1))`. -/
theorem welch_frame_lower_bound {D M : ℕ} (hD : 0 < D) (hM : 1 < M)
    (lam : Fin D → ℝ) (hTr : ∑ k : Fin D, lam k = M)
    (G : Fin M → Fin M → ℝ) (hdiag : ∀ x, G x x = 1)
    (hFrob : ∑ x : Fin M, ∑ y : Fin M, G x y = ∑ k : Fin D, (lam k) ^ 2) :
    welchFloor (D : ℝ) (M : ℝ) ≤ meanOffDiagOverlap M G := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hM)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  have hcs := cauchy_schwarz_sum_sq (Finset.univ : Finset (Fin D)) lam
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [hTr] at hcs
  have hsplit := gram_sum_split M G hdiag
  have hoff : (M : ℝ) ^ 2 / (D : ℝ) - (M : ℝ) ≤ ∑ x : Fin M, ∑ y ∈ Finset.univ.erase x, G x y := by
    have h1 : (M : ℝ) ^ 2 / (D : ℝ) ≤ ∑ k : Fin D, (lam k) ^ 2 := by
      rw [div_le_iff₀ hD_pos]
      linarith
    linarith
  unfold welchFloor meanOffDiagOverlap
  rw [div_le_div_iff₀ (mul_pos hD_pos hM1_pos) (mul_pos hM_pos hM1_pos)]
  have hmul : ((M : ℝ) - (D : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) =
      ((M : ℝ) ^ 2 / (D : ℝ) - (M : ℝ)) * ((D : ℝ) * ((M : ℝ) - 1)) := by
    field_simp
    ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hoff (le_of_lt (mul_pos hD_pos hM1_pos))

/-- **Theorem B.4b (Exact Tight-Frame Equality Characterization)**:
The Welch lower bound is attained with equality iff all frame eigenvalues equal `M / D`. -/
theorem welch_equality_iff_tight_frame {D M : ℕ} (hD : 0 < D) (hM : 1 < M)
    (lam : Fin D → ℝ) (hTr : ∑ k : Fin D, lam k = M)
    (G : Fin M → Fin M → ℝ) (hdiag : ∀ x, G x x = 1)
    (hFrob : ∑ x : Fin M, ∑ y : Fin M, G x y = ∑ k : Fin D, (lam k) ^ 2) :
    meanOffDiagOverlap M G = welchFloor (D : ℝ) (M : ℝ) ↔
      ∀ k : Fin D, lam k = (M : ℝ) / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hM)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  have hsplit := gram_sum_split M G hdiag
  have heq_frob : meanOffDiagOverlap M G = welchFloor (D : ℝ) (M : ℝ) ↔
      (∑ k : Fin D, lam k) ^ 2 = ((Finset.univ : Finset (Fin D)).card : ℝ) * ∑ k : Fin D, (lam k) ^ 2 := by
    unfold meanOffDiagOverlap welchFloor
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [hTr, div_eq_div_iff (ne_of_gt (mul_pos hM_pos hM1_pos)) (ne_of_gt (mul_pos hD_pos hM1_pos))]
    constructor
    · intro h
      have h1 : (∑ x : Fin M, ∑ y ∈ Finset.univ.erase x, G x y) * (D : ℝ) = ((M : ℝ) - (D : ℝ)) * (M : ℝ) := by
        have hM1_ne : (M : ℝ) - 1 ≠ 0 := ne_of_gt hM1_pos
        nlinarith
      nlinarith
    · intro h
      have h1 : ∑ x : Fin M, ∑ y ∈ Finset.univ.erase x, G x y = (M : ℝ) ^ 2 / (D : ℝ) - (M : ℝ) := by
        have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
        have h2 : ∑ k : Fin D, (lam k) ^ 2 = (M : ℝ) ^ 2 / (D : ℝ) := by
          field_simp; linarith
        linarith
      rw [h1]
      field_simp
      ring
  rw [heq_frob, cauchy_schwarz_sum_sq_eq_iff]
  constructor
  · intro hconst k
    have hsum : ∑ j : Fin D, lam j = (D : ℝ) * lam k := by
      have : ∀ j ∈ (Finset.univ : Finset (Fin D)), lam j = lam k := fun j _ => hconst j (Finset.mem_univ _) k (Finset.mem_univ _)
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hTr] at hsum
    field_simp
    linarith
  · intro hval i _ j _
    rw [hval i, hval j]

/-- Compression-ratio Welch floor identity: for `M = D_A · D_P`, `welchFloor D_A (D_A · D_P) = (D_P - 1) / (D_A · D_P - 1)`. -/
theorem welch_compression_ratio_form {D_A D_P : ℝ} (hA : 0 < D_A) (hL : 1 < D_A * D_P) :
    welchFloor D_A (D_A * D_P) = (D_P - 1) / (D_A * D_P - 1) := by
  unfold welchFloor
  have hA_ne : D_A ≠ 0 := ne_of_gt hA
  have hL_ne : D_A * D_P - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Overlap localization ratio `L_coll = (∑_{i ∈ S} g_i²) / (∑_{i ∈ S} g_i)`. -/
noncomputable def localizationRatio {α : Type*} (S : Finset α) (g : α → ℝ) : ℝ :=
  (∑ i ∈ S, (g i) ^ 2) / (∑ i ∈ S, g i)

/-- **Theorem B.5a**: Mean overlap never exceeds the localization ratio (`mean ≤ L_coll`). -/
theorem mean_le_localizationRatio {α : Type*} (S : Finset α) (g : α → ℝ)
    (hS : S.Nonempty) (hsum : 0 < ∑ i ∈ S, g i) :
    (∑ i ∈ S, g i) / (S.card : ℝ) ≤ localizationRatio S g := by
  unfold localizationRatio
  have hcard : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [div_le_div_iff₀ hcard hsum]
  have hcs := cauchy_schwarz_sum_sq S g
  nlinarith

/-- **Theorem B.5b**: Localization ratio is bounded above by any uniform upper bound `g_max` on `g`. -/
theorem localizationRatio_le_max {α : Type*} (S : Finset α) (g : α → ℝ) (g_max : ℝ)
    (hnn : ∀ i ∈ S, 0 ≤ g i) (hmax : ∀ i ∈ S, g i ≤ g_max) (hsum : 0 < ∑ i ∈ S, g i) :
    localizationRatio S g ≤ g_max := by
  unfold localizationRatio
  rw [div_le_iff₀ hsum]
  calc ∑ i ∈ S, (g i) ^ 2
      = ∑ i ∈ S, g i * g i := by congr 1; ext i; ring
    _ ≤ ∑ i ∈ S, g i * g_max :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hnn i hi)
    _ = g_max * ∑ i ∈ S, g i := by rw [← Finset.sum_mul]; ring

/-- **Theorem B.5c**: For overlaps `g_i ∈ [0, 1]`, `L_coll ≤ 1`. -/
theorem localizationRatio_le_one {α : Type*} (S : Finset α) (g : α → ℝ)
    (hnn : ∀ i ∈ S, 0 ≤ g i) (hle : ∀ i ∈ S, g i ≤ 1) (hsum : 0 < ∑ i ∈ S, g i) :
    localizationRatio S g ≤ 1 :=
  localizationRatio_le_max S g 1 hnn hle hsum

/-- **Theorem B.5d (Exact Binary Collision Rigidity Characterization)**:
For overlaps `g_i ∈ [0, 1]` with positive total mass, `L_coll = 1 ↔ ∀ i ∈ S, g_i = 0 ∨ g_i = 1`. -/
theorem localizationRatio_eq_one_iff_binary {α : Type*} (S : Finset α) (g : α → ℝ)
    (hnn : ∀ i ∈ S, 0 ≤ g i) (hle : ∀ i ∈ S, g i ≤ 1) (hsum : 0 < ∑ i ∈ S, g i) :
    localizationRatio S g = 1 ↔ ∀ i ∈ S, g i = 0 ∨ g i = 1 := by
  unfold localizationRatio
  rw [div_eq_one_iff_eq (ne_of_gt hsum)]
  have hdiff : ∑ i ∈ S, g i * (1 - g i) = (∑ i ∈ S, g i) - (∑ i ∈ S, (g i) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hterm_nn : ∀ i ∈ S, 0 ≤ g i * (1 - g i) := fun i hi =>
    mul_nonneg (hnn i hi) (sub_nonneg.mpr (hle i hi))
  constructor
  · intro heq i hi
    have hzero : ∑ j ∈ S, g j * (1 - g j) = 0 := by linarith
    have hi0 : g i * (1 - g i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero i hi
    rcases mul_eq_zero.mp hi0 with h0 | h1
    · left; exact h0
    · right; linarith
  · intro hbin
    have hzero : ∑ j ∈ S, g j * (1 - g j) = 0 := Finset.sum_eq_zero fun j hj => by
      rcases hbin j hj with h0 | h1
      · rw [h0, zero_mul]
      · rw [h1, sub_self, mul_zero]
    linarith

/-- **Theorem B.5e (Clifford Collision Inevitability)**:
Any binary-overlap ensemble (`g_i ∈ {0, 1}`) with strictly positive overlap mass
(guaranteed by Theorem B.4 whenever `M > D`) must contain an exact collision `g_i = 1`,
forcing worst-case separation margin `1 - max g_i = 0`. -/
theorem binary_positive_mass_has_exact_collision {α : Type*} (S : Finset α) (g : α → ℝ)
    (hbin : ∀ i ∈ S, g i = 0 ∨ g i = 1) (hsum : 0 < ∑ i ∈ S, g i) :
    ∃ i ∈ S, g i = 1 := by
  by_contra hno
  push_neg at hno
  have hzero : ∑ i ∈ S, g i = 0 := Finset.sum_eq_zero fun i hi => by
    rcases hbin i hi with h0 | h1
    · exact h0
    · exact absurd h1 (hno i hi)
  linarith

/-- **Theorem B.4c (Exact Weighted Overlap–Gain Conservation Identity)**:
For any non-isometric Kraus map satisfying `V_s V_s† = D_P I_A` on `M = D_A · D_P` orthonormal
inputs with branch gains `g_x` (`∑_x g_x = M`), unit diagonal overlaps `O_{xx} = 1`, and
Frobenius norm identity `∑_{x, y} g_x g_y O_{xy} = Tr((V_s V_s†)²) = D_A · D_P²`, the exact
gain-weighted off-diagonal overlap mass is strictly coupled to the input gain variance
`V_in = (1/M) ∑_x (g_x - 1)²` via
`∑_{x ≠ y} g_x g_y O_{xy} = M · (D_P - 1 - V_in)`. -/
theorem weighted_overlap_gain_conservation {M : ℕ} (hM : 0 < M)
    (D_P : ℝ) (g : Fin M → ℝ) (O : Fin M → Fin M → ℝ)
    (hdiag : ∀ x : Fin M, O x x = 1)
    (hsum_g : ∑ x : Fin M, g x = (M : ℝ))
    (hFrob : ∑ x : Fin M, ∑ y : Fin M, g x * g y * O x y = (M : ℝ) * D_P) :
    ∑ x : Fin M, ∑ y ∈ Finset.univ.erase x, g x * g y * O x y =
      (M : ℝ) * (D_P - 1 - (∑ x : Fin M, (g x - 1) ^ 2) / (M : ℝ)) := by
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM)
  have hsplit : ∑ x : Fin M, ∑ y : Fin M, g x * g y * O x y =
      (∑ x : Fin M, (g x) ^ 2) + ∑ x : Fin M, ∑ y ∈ Finset.univ.erase x, g x * g y * O x y := by
    have hrow : ∀ x : Fin M, ∑ y : Fin M, g x * g y * O x y =
        (g x) ^ 2 + ∑ y ∈ Finset.univ.erase x, g x * g y * O x y := by
      intro x
      rw [← Finset.add_sum_erase Finset.univ (fun y => g x * g y * O x y) (Finset.mem_univ x),
          hdiag x]
      ring
    simp_rw [hrow]
    rw [Finset.sum_add_distrib]
  have hvar : ∑ x : Fin M, (g x - 1) ^ 2 = (∑ x : Fin M, (g x) ^ 2) - (M : ℝ) := by
    have hpt : ∀ x ∈ (Finset.univ : Finset (Fin M)), (g x - 1) ^ 2 = (g x) ^ 2 - 2 * g x + 1 :=
      fun x _ => by ring
    have h2g : ∑ x : Fin M, 2 * g x = 2 * ∑ x : Fin M, g x := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        h2g, hsum_g, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    ring
  rw [hvar]
  have h1 : (M : ℝ) * (D_P - 1 - ((∑ x : Fin M, (g x) ^ 2) - (M : ℝ)) / (M : ℝ)) =
      (M : ℝ) * D_P - ∑ x : Fin M, (g x) ^ 2 := by
    field_simp [hM_ne]
    ring
  rw [h1]
  linarith

/-- **Theorem B.4d (Input--Output Double-Averaged Gain-Variance Duality)**:
For any branch-gain matrix `g_{s,x}`, the input-basis average of the fixed-input branch
variance `V_out^(x) = (1/D_P) ∑_s (g_{s,x} - 1)²` equals identically the branch average
of the fixed-branch input variance `V_in^(s) = (1/D_L) ∑_x (g_{s,x} - 1)²`. -/
theorem double_avg_gain_variance_duality {D_P D_L : ℕ} (hP : 0 < D_P) (hL : 0 < D_L)
    (g : Fin D_P → Fin D_L → ℝ) :
    (∑ x : Fin D_L, (∑ s : Fin D_P, (g s x - 1) ^ 2) / (D_P : ℝ)) / (D_L : ℝ) =
      (∑ s : Fin D_P, (∑ x : Fin D_L, (g s x - 1) ^ 2) / (D_L : ℝ)) / (D_P : ℝ) := by
  have _ := hP
  have _ := hL
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, mul_comm (D_P : ℝ) (D_L : ℝ),
      Finset.sum_comm]

/-- **Theorem B.4e (Double-Averaged Overlap--Variance Conservation Law)**:
Averaging `weighted_overlap_gain_conservation` over all `D_P` branches and invoking
`double_avg_gain_variance_duality` links the fixed-input gain variance `E_x[V_out^(x)]`
directly to the weighted off-diagonal overlap mass:
`(1/(D_P D_L)) ∑_s ∑_{x ≠ y} g_{s,x} g_{s,y} O_{xy}^(s) + E_x[V_out^(x)] = D_P - 1`. -/
theorem double_avg_weighted_overlap_conservation {D_P D_L : ℕ} (hP : 0 < D_P) (hL : 0 < D_L)
    (g : Fin D_P → Fin D_L → ℝ) (O : Fin D_P → Fin D_L → Fin D_L → ℝ)
    (hdiag : ∀ s : Fin D_P, ∀ x : Fin D_L, O s x x = 1)
    (hsum_g : ∀ s : Fin D_P, ∑ x : Fin D_L, g s x = (D_L : ℝ))
    (hFrob : ∀ s : Fin D_P, ∑ x : Fin D_L, ∑ y : Fin D_L, g s x * g s y * O s x y = (D_L : ℝ) * (D_P : ℝ)) :
    (∑ s : Fin D_P, ∑ x : Fin D_L, ∑ y ∈ Finset.univ.erase x, g s x * g s y * O s x y) / ((D_P : ℝ) * (D_L : ℝ)) +
      (∑ x : Fin D_L, (∑ s : Fin D_P, (g s x - 1) ^ 2) / (D_P : ℝ)) / (D_L : ℝ) = (D_P : ℝ) - 1 := by
  have hP_ne : (D_P : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hP)
  have hL_ne : (D_L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  have hbr : ∀ s ∈ (Finset.univ : Finset (Fin D_P)),
      ∑ x : Fin D_L, ∑ y ∈ Finset.univ.erase x, g s x * g s y * O s x y =
        (D_L : ℝ) * ((D_P : ℝ) - 1 - (∑ x : Fin D_L, (g s x - 1) ^ 2) / (D_L : ℝ)) :=
    fun s _ => weighted_overlap_gain_conservation hL (D_P : ℝ) (g s) (O s) (hdiag s) (hsum_g s) (hFrob s)
  rw [Finset.sum_congr rfl hbr, double_avg_gain_variance_duality hP hL g]
  have hsum_split : ∑ s : Fin D_P, (D_L : ℝ) * ((D_P : ℝ) - 1 - (∑ x : Fin D_L, (g s x - 1) ^ 2) / (D_L : ℝ)) =
      (D_L : ℝ) * ((D_P : ℝ) * ((D_P : ℝ) - 1) - ∑ s : Fin D_P, (∑ x : Fin D_L, (g s x - 1) ^ 2) / (D_L : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_split]
  field_simp [hP_ne, hL_ne]
  ring

end ProjectedPurification
