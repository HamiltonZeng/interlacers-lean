module

public import SAC.Rank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace SAC

open Matrix MvPolynomial

noncomputable def dMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal z - A

noncomputable def dPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
  Matrix.diagonal X - A.map MvPolynomial.C

noncomputable def cofV {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  (dPoly A).adjugate k i

noncomputable def coordT (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ k : Fin n, X k

noncomputable def kernelB {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  if k = i then x i else (A *ᵥ x) k / x k

noncomputable def treeW {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  (Matrix.diagonal ((A.map MvPolynomial.C) *ᵥ X) -
    Matrix.diagonal X * A.map MvPolynomial.C).adjugate i i

private lemma eval_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (k : Fin n) :
    eval x (((A.map MvPolynomial.C) *ᵥ X) k) = (A *ᵥ x) k := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, eval_C, eval_X]

private lemma map_eval_dPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (dPoly A).map (eval z) = dMat A z := by
  ext r c
  simp only [dPoly, dMat, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.diagonal_apply,
    eval_C]
  split_ifs <;> simp

theorem eval_cofV {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) (z : Fin n → ℝ) :
    eval z (cofV A i k) = (dMat A z).adjugate k i := by
  unfold cofV
  have h : ((eval z).mapMatrix (dPoly A).adjugate) k i =
      (((eval z).mapMatrix (dPoly A)).adjugate) k i :=
    congrArg (fun N => N k i) (RingHom.map_adjugate (eval z) (dPoly A))
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h
  rw [h, map_eval_dPoly]

theorem eval_coordT {n : ℕ} (x : Fin n → ℝ) :
    eval x (coordT n) = ∏ k, x k := by
  simp only [coordT, map_prod, eval_X]

theorem eval_treeW {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) :
    eval x (treeW A i) =
      (Matrix.diagonal (A *ᵥ x) - Matrix.diagonal x * A).adjugate i i := by
  unfold treeW
  set M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℝ) :=
    Matrix.diagonal ((A.map MvPolynomial.C) *ᵥ X) - Matrix.diagonal X * A.map MvPolynomial.C
  have h : ((eval x).mapMatrix M.adjugate) i i =
      (((eval x).mapMatrix M).adjugate) i i :=
    congrArg (fun N => N i i) (RingHom.map_adjugate (eval x) M)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h
  have hM : M.map (eval x) = Matrix.diagonal (A *ᵥ x) - Matrix.diagonal x * A := by
    ext r c
    simp only [M, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.diagonal_mul, map_mul,
      eval_X, eval_C, Matrix.diagonal_apply]
    split_ifs
    · simp [eval_mulVec]
    · simp
  rw [h, hM]

theorem kernelB_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∀ k, ∃ H : MvPolynomial (Fin n) ℝ,
      ∀ x, eval x (coordT n) ≠ 0 → eval x H = eval x (coordT n) * kernelB A i x k := by
  intro k
  by_cases hki : k = i
  · refine ⟨coordT n * X i, ?_⟩
    intro x _
    simp only [map_mul, eval_X, kernelB, hki, ↓reduceIte]
  · refine ⟨(∏ j ∈ Finset.univ.erase k, X j) * ((A.map MvPolynomial.C) *ᵥ X) k, ?_⟩
    intro x hne
    rw [eval_coordT] at hne ⊢
    have hprod : ∏ j : Fin n, x j = x k * ∏ j ∈ Finset.univ.erase k, x j :=
      (Finset.mul_prod_erase Finset.univ x (Finset.mem_univ k)).symm
    have hxk : x k ≠ 0 := by
      intro h0
      apply hne
      rw [hprod, h0, zero_mul]
    simp only [kernelB, hki, ↓reduceIte, map_mul, map_prod, eval_X, eval_mulVec]
    rw [hprod, mul_comm (x k), mul_assoc, mul_div_cancel₀ _ hxk]

#print axioms eval_cofV
#print axioms eval_coordT
#print axioms eval_treeW
#print axioms kernelB_coord

end SAC
