module

public import SAC.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Basic.Real.Basic

public section

namespace SAC

open Matrix

theorem kernel_adj_scale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : Fin n → ℝ) (hx : ∀ k, x k ≠ 0) (z : Fin n → ℝ)
    (hz : ∀ k, k ≠ i → z k = (A *ᵥ x) k / x k) (k : Fin n) :
    (∏ j, x j) * (Matrix.diagonal z - A).adjugate k i =
      (Matrix.diagonal (A *ᵥ x) - Matrix.diagonal x * A).adjugate i i * x k := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal z - A
  let R : Matrix (Fin n) (Fin n) ℝ := M.updateRow i (Pi.single i (1 : ℝ))
  let N : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (A *ᵥ x) - Matrix.diagonal x * A
  have hRx : R *ᵥ x = x i • Pi.single i (1 : ℝ) := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [R, Matrix.mulVec, Matrix.updateRow_self]
    · have hrow : R j = M j := Matrix.updateRow_ne hji
      have hmul : (R *ᵥ x) j = (M *ᵥ x) j := by
        simp [Matrix.mulVec, hrow]
      rw [hmul]
      simp [M, Matrix.sub_mulVec, Matrix.mulVec_diagonal, hz j hji, div_mul_cancel₀ _ (hx j),
        Pi.single_eq_of_ne hji]
  have hRadj : R.adjugate k i = M.adjugate k i := by
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
    congr 1
    ext r c
    by_cases hri : r = i
    · subst hri
      simp [R, Matrix.updateRow_self]
    · simp [R, Matrix.updateRow_ne hri]
  have h1 : x i * M.adjugate k i = R.det * x k := by
    have hvec := congrArg (fun v => (R.adjugate *ᵥ v) k) hRx
    have hlhs : (R.adjugate *ᵥ (R *ᵥ x)) k = R.det * x k := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      change (R.det • (1 : Matrix (Fin n) (Fin n) ℝ) k) ⬝ᵥ x = R.det * x k
      rw [smul_dotProduct, smul_eq_mul]
      change R.det * ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) k = R.det * x k
      rw [Matrix.one_mulVec]
    have hrhs : (R.adjugate *ᵥ (x i • Pi.single i (1 : ℝ))) k = x i * M.adjugate k i := by
      simp [Matrix.mulVec_smul, Matrix.mulVec_single, hRadj]
    rw [hlhs, hrhs] at hvec
    exact hvec.symm
  have hEq : Matrix.diagonal x * R = N.updateRow i (x i • Pi.single i (1 : ℝ)) := by
    ext j l
    by_cases hji : j = i
    · subst hji
      simp [R, Matrix.diagonal_mul, Matrix.updateRow_self]
    · rw [Matrix.updateRow_ne hji]
      simp only [Matrix.diagonal_mul, R, Matrix.updateRow_ne hji, M, N, Matrix.sub_apply]
      by_cases hjl : j = l
      · subst hjl
        simp only [Matrix.diagonal_apply_eq, hz j hji]
        rw [mul_sub, mul_div_cancel₀ _ (hx j)]
      · simp [Matrix.diagonal_apply_ne _ hjl]
  have h2 : (∏ j, x j) * R.det = x i * N.adjugate i i := by
    have hdet := congrArg Matrix.det hEq
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_updateRow_smul] at hdet
    rw [Matrix.adjugate_apply]
    exact hdet
  apply mul_left_cancel₀ (hx i)
  calc
    x i * ((∏ j, x j) * M.adjugate k i)
        = (∏ j, x j) * (x i * M.adjugate k i) := by rw [mul_left_comm]
    _ = (∏ j, x j) * (R.det * x k) := by rw [h1]
    _ = ((∏ j, x j) * R.det) * x k := by rw [mul_assoc]
    _ = (x i * N.adjugate i i) * x k := by rw [h2]
    _ = x i * (N.adjugate i i * x k) := by rw [mul_assoc]

theorem kernel_adj_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : Fin n → ℝ) (hx : ∀ k, x k ≠ 0) (z : Fin n → ℝ)
    (hz : ∀ k, k ≠ i → z k = (A *ᵥ x) k / x k) :
    (Matrix.diagonal (A *ᵥ x) - Matrix.diagonal x * A).adjugate i i * x i =
      (∏ j, x j) * (Matrix.diagonal z - A).adjugate i i :=
  (kernel_adj_scale A i x hx z hz i).symm

#print axioms kernel_adj_scale
#print axioms kernel_adj_diag

end SAC
