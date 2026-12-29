module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import SAC.Rank

public section

namespace SAC

open Matrix

theorem adjugate_add_single_col {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i k : Fin n) (c : R) :
    (M + Matrix.single i i c).adjugate k i = M.adjugate k i := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  congr 1
  ext r s
  by_cases hr : r = i
  · subst hr
    simp [Matrix.updateRow_self]
  · simp [hr, Ne.symm hr]

theorem adjugate_add_single_row {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i k : Fin n) (c : R) :
    (M + Matrix.single i i c).adjugate i k = M.adjugate i k := by
  have h1 : (M + Matrix.single i i c).adjugate i k =
      ((M + Matrix.single i i c)ᵀ).adjugate k i := by
    rw [← Matrix.adjugate_transpose, Matrix.transpose_apply]
  have h2 : M.adjugate i k = (Mᵀ).adjugate k i := by
    rw [← Matrix.adjugate_transpose, Matrix.transpose_apply]
  have hT : (M + Matrix.single i i c)ᵀ = Mᵀ + Matrix.single i i c := by
    ext r s
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply]
    by_cases h : i = s ∧ i = r
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have h' : ¬ (i = r ∧ i = s) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  rw [h1, h2, hT, adjugate_add_single_col]

theorem adj_update_mul {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (j k : Fin n) :
    let N := M + Matrix.single i i (1 : R)
    N.det * M.adjugate j k - M.det * N.adjugate j k = M.adjugate j i * M.adjugate i k := by
  intro N
  have hNM : N - M = Matrix.single i i (1 : R) := by
    simp [N]
  have h_lhs : M.adjugate * (N - M) * N.adjugate =
      N.det • M.adjugate - M.det • N.adjugate := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M.adjugate N N.adjugate,
      Matrix.mul_adjugate, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have h_rhs : (M.adjugate * (N - M) * N.adjugate) j k = M.adjugate j i * N.adjugate i k := by
    rw [hNM, Matrix.mul_apply]
    have h1 : ∀ l, (M.adjugate * Matrix.single i i (1 : R)) j l =
        if l = i then M.adjugate j i else 0 := by
      intro l
      rw [Matrix.mul_apply]
      by_cases hl : l = i
      · rw [hl]
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hr
          simp [Ne.symm hr]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · simp only [hl, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro r _
        simp [Ne.symm hl]
    simp_rw [h1]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [hl]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h_eq := congr_fun (congr_fun h_lhs j) k
  rw [h_rhs, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul] at h_eq
  rw [← h_eq]
  congr 1
  exact adjugate_add_single_row M i k 1

theorem rayleigh_identity {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (i : Fin n) :
    let N := M + Matrix.single i i (1 : ℝ)
    let v := fun k => M.adjugate k i
    N.det * (B * M.adjugate).trace - M.det * (B * N.adjugate).trace = v ⬝ᵥ B *ᵥ v := by
  intro N v
  have hAdjSymm : M.adjugate.IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose, hM.eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have h_adj := adj_update_mul M i k j
  dsimp only at h_adj
  have h_sym : M.adjugate i j = M.adjugate j i := by
    have := congr_fun (congr_fun hAdjSymm.eq j) i
    simpa [Matrix.transpose_apply] using this
  rw [mul_left_comm N.det, mul_left_comm M.det, ← mul_sub, h_adj, h_sym]
  dsimp only [v]
  rw [mul_comm (M.adjugate k i), ← mul_assoc, mul_comm (B j k), mul_assoc]

end SAC

#print axioms SAC.adjugate_add_single_col
#print axioms SAC.adjugate_add_single_row
#print axioms SAC.adj_update_mul
#print axioms SAC.rayleigh_identity
