import Revision.UpperSize
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Star.Real

namespace Revision
noncomputable section
open Matrix Module
variable {n s : ℕ}
local notation "Rect" => Matrix (Fin s) (Fin n) ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

-- Transposed coordinates for the compression in Section 6.
def compression (R : Rect) : Submodule ℝ Rect where
  carrier := {X | ∃ S : Mat, S.IsSymm ∧ X = R * S}
  zero_mem' := ⟨0, by rw [Matrix.IsSymm, transpose_zero], by simp⟩
  add_mem' := by
    rintro _ _ ⟨S,hS,rfl⟩ ⟨T,hT,rfl⟩
    exact ⟨S+T,hS.add hT,(Matrix.mul_add R S T).symm⟩
  smul_mem' := by
    rintro c _ ⟨S,hS,rfl⟩
    exact ⟨c • S,by rw [Matrix.IsSymm, transpose_smul,hS.eq],by simp⟩

theorem compression_dim (R : Rect) (B : Mat) (h : B = Rᵀ * R) :
    finrank ℝ (compression R) = n * B.rank - B.rank.choose 2 := by
  let L : compression R →ₗ[ℝ] Mat :=
    { toFun := fun X => Rᵀ * X.val
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := by intro c X; simp }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X hx
    change Rᵀ * X.val = 0 at hx
    obtain ⟨S,_,hS⟩ := X.property
    apply Subtype.ext
    change X.val = 0
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_eq_transpose_of_trivial]
    conv => lhs; lhs; rw [hS,transpose_mul]
    rw [Matrix.mul_assoc, hx, Matrix.mul_zero]
  apply le_antisymm
  · apply matrix_upper B L inj
    intro X
    obtain ⟨S,hS,e⟩ := X.property
    exact ⟨S,hS,by change Rᵀ * X.val = B * S; rw [e,h,Matrix.mul_assoc]⟩
  · apply matrix_lower B L
    intro x
    have sym : (vecMulVec x x).IsSymm := by rw [IsSymm,transpose_vecMulVec]
    exact ⟨⟨R * vecMulVec x x,_,sym,rfl⟩, by
      change Rᵀ * (R * vecMulVec x x) = _
      rw [h,Matrix.mul_assoc]⟩

#print axioms compression_dim
end
end Revision
