import Revision.Universal

namespace Revision
open Matrix SAC
noncomputable section
variable {r k : ℕ}
local notation "I" => Fin r
local notation "J" => Fin k
local notation "Sq" => Matrix (Fin r) (Fin r) ℝ
local notation "Rect" => Matrix (Fin r) (Fin k) ℝ

-- Replacing one top row commutes with taking the Schur complement.
theorem corner_adj (Z : Sq) (F : Rect) (G : Matrix J I ℝ)
    (D : Matrix J J ℝ) [Invertible D] (i j : I) :
    (fromBlocks Z F G D).adjugate (.inl i) (.inl j) =
      D.det * (Z - F * ⅟D * G).adjugate i j := by
  have update : (fromBlocks Z F G D).updateRow (.inl j) (Pi.single (.inl i) 1) =
      fromBlocks (Z.updateRow j (Pi.single i 1)) (F.updateRow j 0) G D := by
    ext a b
    cases a with
    | inl a =>
      cases b <;> by_cases e : a = j <;> simp [e,Pi.single_apply]
    | inr a => cases b <;> simp
  have schur : Z.updateRow j (Pi.single i 1) - F.updateRow j 0 * ⅟D * G =
      (Z - F * ⅟D * G).updateRow j (Pi.single i 1) := by
    ext a b
    by_cases e : a = j <;> simp [e,Matrix.mul_apply]
  rw [adjugate_apply,update,det_fromBlocks₂₂,schur,adjugate_apply]

def padded (B : Sq) (k : ℕ) : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ :=
  fromBlocks B 0 0 0

theorem trace_corner (Z B : Sq) (F : Rect) (G : Matrix J I ℝ)
    (D : Matrix J J ℝ) [Invertible D] :
    (padded B k * (fromBlocks Z F G D).adjugate).trace =
      D.det * (B * (Z - F * ⅟D * G).adjugate).trace := by
  simp only [trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_sum_type,padded,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,corner_adj,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def config (C : Rect) (z : I → ℝ) (y : J → ℝ) : Sq :=
  diagonal z + C * diagonal y * Cᵀ

def auxBlock (y : J → ℝ) : Matrix J J ℝ := diagonal fun j => -(y j)⁻¹

theorem block_identity (C : Rect) (B : Sq) (z : I → ℝ) (y : J → ℝ) (hy : Positive y) :
    let H := fromBlocks (diagonal z) (-C) (-Cᵀ) (auxBlock y)
    (auxBlock y).det ≠ 0 ∧ H.det = (auxBlock y).det * (config C z y).det ∧
    (padded B k * H.adjugate).trace =
      (auxBlock y).det * (B * (config C z y).adjugate).trace := by
  have inv : auxBlock y * (-diagonal y) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [auxBlock,(hy i).ne']
    · simp [auxBlock,h]
  have inv' : (-diagonal y) * auxBlock y = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [auxBlock,(hy i).ne']
    · simp [auxBlock,h]
  let : Invertible (auxBlock y) := ⟨-diagonal y, inv', inv⟩
  have hi : ⅟(auxBlock y) = -diagonal y := rfl
  have sub : diagonal z - (-C) * ⅟(auxBlock y) * (-Cᵀ) = config C z y := by
    simp only [hi,Matrix.neg_mul,Matrix.mul_neg,neg_neg,sub_neg_eq_add,config]
  dsimp only
  rw [det_fromBlocks₂₂,trace_corner,sub]
  exact ⟨(isUnit_iff_isUnit_det _ |>.mp (isUnit_of_invertible _)).ne_zero,rfl,rfl⟩

#print axioms corner_adj
#print axioms block_identity
end
end Revision
