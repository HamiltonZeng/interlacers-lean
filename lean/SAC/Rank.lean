module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

public section

open Matrix

namespace SAC

/-- Converse Gram identity: for any real `m × n` matrix `A`, the quadratic form of the Gram matrix
`Aᵀ * A` at `x` equals the sum of squares of the `m` linear forms `(A *ᵥ x) k`. -/
theorem gram_quadraticForm {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Aᵀ * A) *ᵥ x = ∑ k : Fin m, ((A *ᵥ x) k) ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, sq]

/-- Polarization: two real symmetric `n × n` matrices inducing the same quadratic form are equal. -/
theorem eq_of_quadraticForm_eq {n : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hC : C.IsSymm)
    (h : ∀ x : Fin n → ℝ, x ⬝ᵥ B *ᵥ x = x ⬝ᵥ C *ᵥ x) :
    B = C := by
  have hpol : ∀ x y : Fin n → ℝ, x ⬝ᵥ B *ᵥ y = x ⬝ᵥ C *ᵥ y := by
    intro x y
    have hexpand : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm →
        (x + y) ⬝ᵥ M *ᵥ (x + y) =
          x ⬝ᵥ M *ᵥ x + (x ⬝ᵥ M *ᵥ y + x ⬝ᵥ M *ᵥ y) + y ⬝ᵥ M *ᵥ y := by
      intro M hM
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hM.dotProduct_mulVec_comm (x := y) (y := x),
        ← add_assoc (x ⬝ᵥ M *ᵥ x + x ⬝ᵥ M *ᵥ y) (x ⬝ᵥ M *ᵥ y) (y ⬝ᵥ M *ᵥ y),
        add_assoc (x ⬝ᵥ M *ᵥ x) (x ⬝ᵥ M *ᵥ y) (x ⬝ᵥ M *ᵥ y)]
    have hxy := h (x + y)
    rw [hexpand B hB, hexpand C hC, h x, h y] at hxy
    have h2 : x ⬝ᵥ B *ᵥ y + x ⬝ᵥ B *ᵥ y = x ⬝ᵥ C *ᵥ y + x ⬝ᵥ C *ᵥ y :=
      add_left_cancel (add_right_cancel hxy)
    rw [← two_mul, ← two_mul] at h2
    have htwo : (2 : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < 1 + 1 := add_pos Real.zero_lt_one Real.zero_lt_one
      rw [← two_mul, mul_one] at hpos
      exact ne_of_gt hpos
    exact mul_left_cancel₀ htwo h2
  ext i j
  have hij := hpol (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  simp only [mulVec_single_one, single_one_dotProduct] at hij
  exact hij

/-- If a real symmetric `n × n` matrix `B` has quadratic form equal to the sum of squares of the
`m` linear forms given by the rows of `A`, then `B = Aᵀ * A`. -/
theorem eq_transpose_mul_self_of_quadraticForm {n m : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ B *ᵥ x = ∑ k : Fin m, ((A *ᵥ x) k) ^ 2) :
    B = Aᵀ * A := by
  refine eq_of_quadraticForm_eq hB (isSymm_transpose_mul_self A) fun x => ?_
  rw [hquad x, gram_quadraticForm A x]

/-- If a real symmetric `n × n` matrix `B` has quadratic form equal to the sum of squares of `m`
real linear forms, then `B.rank ≤ m`. -/
theorem rank_le_of_quadraticForm {n m : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ B *ᵥ x = ∑ k : Fin m, ((A *ᵥ x) k) ^ 2) :
    B.rank ≤ m := by
  rw [eq_transpose_mul_self_of_quadraticForm hB A hquad]
  exact (rank_mul_le_right Aᵀ A).trans (rank_le_height A)

/-- Combined statement: a real symmetric `n × n` matrix whose quadratic form is a sum of squares of
`m` real linear forms equals `Aᵀ * A` and has rank at most `m`. -/
theorem eq_transpose_mul_self_and_rank_le_of_quadraticForm {n m : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ B *ᵥ x = ∑ k : Fin m, ((A *ᵥ x) k) ^ 2) :
    B = Aᵀ * A ∧ B.rank ≤ m :=
  ⟨eq_transpose_mul_self_of_quadraticForm hB A hquad, rank_le_of_quadraticForm hB A hquad⟩

end SAC

#print axioms SAC.gram_quadraticForm
#print axioms SAC.eq_of_quadraticForm_eq
#print axioms SAC.eq_transpose_mul_self_of_quadraticForm
#print axioms SAC.rank_le_of_quadraticForm
#print axioms SAC.eq_transpose_mul_self_and_rank_le_of_quadraticForm
