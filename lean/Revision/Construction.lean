import Revision.Space
import Revision.Comparison
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace Revision
noncomputable section
open Matrix Module SAC
variable {n s : ℕ}
local notation "Rect" => Matrix (Fin s) (Fin n) ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

def rowMap (R : Rect) (i : Fin s) : compression R →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def compressed (R : Rect) (M : Mat) : Form (compression R) :=
  ∑ j, (Matrix.toBilin' M).compl₁₂ (rowMap R j) (rowMap R j)

theorem compressed_eval (R : Rect) (M : Mat) (X Y : compression R) :
    compressed R M X Y = ∑ j, X.val j ⬝ᵥ M *ᵥ Y.val j := by
  simp only [compressed, LinearMap.sum_apply, LinearMap.compl₁₂_apply, Matrix.toBilin'_apply']
  rfl

theorem compressed_pd (R : Rect) (M : Mat) (hm : M.PosDef) :
    Definite (compressed R M) := by
  have sym : M.IsSymm := by
    simpa [Matrix.IsSymm,Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial]
      using hm.isHermitian
  have nn (y : Fin n → ℝ) : 0 ≤ y ⬝ᵥ M *ᵥ y := by
    simpa using hm.posSemidef.dotProduct_mulVec_nonneg y
  constructor
  · intro x y
    rw [compressed_eval,compressed_eval]
    exact Finset.sum_congr rfl fun j _ => sym.dotProduct_mulVec_comm
  constructor
  · intro x
    rw [compressed_eval]
    exact Finset.sum_nonneg fun j _ => nn (x.val j)
  intro x hx
  rw [compressed_eval] at hx
  apply Subtype.ext
  ext j i
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn (x.val k))).mp hx j
    (Finset.mem_univ j)
  have hz : x.val j = 0 := by
    by_contra ne
    have lt : 0 < x.val j ⬝ᵥ M *ᵥ x.val j := by simpa using hm.dotProduct_mulVec_pos ne
    exact lt.ne' hj
  exact congrFun hz i

def border (R : Rect) : compression R →ₗ[ℝ] ℝ where
  toFun x := (Rᵀ * x.val).trace
  map_add' := by intro a b; simp [Matrix.mul_add]
  map_smul' := by intro c a; simp

theorem border_eval (R : Rect) (Y : compression R) :
    border R Y = ∑ i, R i ⬝ᵥ Y.val i := by
  change (Rᵀ * Y.val).trace = _
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,transpose_apply,dotProduct]
  rw [Finset.sum_comm]

theorem exists_response (A B : Mat) (ha : A.IsSymm) (R : Rect) (hr : B = Rᵀ * R)
    (pd : ∀ z, Positive z → (dMat A z).PosDef) :
    Nonempty (Response A B (compression R)) := by
  have sym (z) : (dMat A z).adjugate.IsSymm := by
    rw [IsSymm,adjugate_transpose,dMat,((isSymm_diagonal z).sub ha).eq]
  let x : (Fin n → ℝ) → compression R := fun z =>
    ⟨R * (dMat A z).adjugate,_,sym z,rfl⟩
  refine ⟨⟨fun z => compressed R (dMat A z),fun i => compressed R (Matrix.single i i 1),
    ?_,?_,border R,x,fun z hz => compressed_pd R _ (pd z hz),?_,?_⟩⟩
  · intro z _ i t
    have shift : dMat A (Function.update z i t) = dMat A (Function.update z i 0) +
        t • Matrix.single i i 1 := by
      ext j k
      by_cases e : j = i <;> by_cases f : k = i <;>
        simp [dMat,diagonal_apply,Matrix.single_apply,e,f] <;> grind
    apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro Y
    simp only [shift,LinearMap.add_apply,LinearMap.smul_apply, compressed_eval,
      Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,dotProduct_smul,smul_eq_mul,
      Finset.mul_sum,Finset.sum_add_distrib]
  · intro i
    refine ⟨s,fun j => (LinearMap.proj i).comp (rowMap R j),?_⟩
    intro X Y
    rw [compressed_eval]
    refine Finset.sum_congr rfl ?_
    intro j _
    change X.val j ⬝ᵥ (Matrix.single i i 1) *ᵥ Y.val j = X.val j i * Y.val j i
    rw [Matrix.single_mulVec,one_mul]
    exact dotProduct_single _ _ _
  · intro z _ w
    rw [compressed_eval,border_eval,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have mul : (x z).val * dMat A z = (dMat A z).det • R := by
      change R * (dMat A z).adjugate * dMat A z = _
      rw [Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
    rw [dotProduct_mulVec,← Matrix.mul_apply_eq_vecMul,mul]
    change ((dMat A z).det • R j) ⬝ᵥ w.val j = _
    rw [smul_dotProduct, smul_eq_mul]
  · intro z _
    change (Rᵀ * (R * (dMat A z).adjugate)).trace = _
    rw [hr,Matrix.mul_assoc]

#print axioms exists_response
end
end Revision
