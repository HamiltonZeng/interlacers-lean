module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public section

open scoped Matrix

namespace SAC

theorem gram_rank_le {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B = Aᵀ * A) :
    B.rank ≤ m := by
  subst hB
  calc
    (Aᵀ * A).rank ≤ Aᵀ.rank := Matrix.rank_mul_le_left Aᵀ A
    _ ≤ m := Matrix.rank_le_width Aᵀ

theorem symmetric_eq_gram_and_rank_le {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G = Aᵀ * A)
    (hBsym : ∀ i j, B i j = B j i)
    (hdiag : ∀ i, B i i = G i i)
    (hpair : ∀ i j, B i i + B i j + B j i + B j j = G i i + G i j + G j i + G j j) :
    B = G ∧ B.rank ≤ m := by
  have hGsym : ∀ i j, G i j = G j i := by
    intro i j
    rw [hG]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm (A k i) (A k j)
  have hBG : B = G := by
    ext i j
    have hBi := hdiag i
    have hBj := hdiag j
    have hij := hpair i j
    have hBs := hBsym i j
    have hGs := hGsym i j
    linarith
  exact ⟨hBG, gram_rank_le A B (hBG.trans hG)⟩

#print axioms gram_rank_le
#print axioms symmetric_eq_gram_and_rank_le

end SAC
