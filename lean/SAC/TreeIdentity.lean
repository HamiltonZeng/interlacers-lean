module

public import SAC.PencilData
public import SAC.KernelAdj
import all SAC.ChartData

public section

namespace SAC

open Matrix MvPolynomial

theorem kernel_chart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∀ x, eval x (coordT n) ≠ 0 → ∀ k,
      eval x (coordT n) * eval (kernelB A i x) (cofV A i k) = eval x (treeW A i) * x k := by
  intro x hx k
  rw [eval_coordT] at hx ⊢
  have hx0 : ∀ m, x m ≠ 0 := by
    intro m hm
    exact hx (Finset.prod_eq_zero (Finset.mem_univ m) hm)
  rw [eval_cofV, eval_treeW]
  exact kernel_adj_scale A i x hx0 (kernelB A i x) (fun m hm => by simp [kernelB, hm]) k

theorem tree_slice_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (i j : Fin n) (x : Fin n → ℝ) (hx : ∀ k, x k ≠ 0)
    (hsgn : ∀ k, k ≠ j → 0 ≤ A k j / x k) :
    ∃ H D : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian ∧ D.PosSemidef ∧
      ∀ t : ℝ, t ^ 2 * eval (Function.update x j t) (treeW A i) =
        eval (Function.update x j t) (coordT n) * (Function.update x j t i) * (H + t • D).det := by
  obtain ⟨H, D, hH, hD, hdet⟩ := kernel_pencil A hA j x hx hsgn
  refine ⟨H, D, hH, hD, fun t => ?_⟩
  by_cases ht : t = 0
  · subst ht
    have hT : eval (Function.update x j 0) (coordT n) = 0 := by
      rw [eval_coordT]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Function.update_self j 0 x)
    simp [hT]
  · set y : Fin n → ℝ := Function.update x j t
    have hy : ∀ k, y k ≠ 0 := by
      intro k
      by_cases hk : k = j
      · subst hk
        simpa [y] using ht
      · simpa [y, hk] using hx k
    have hyj : y j = t := Function.update_self j t x
    set z : Fin n → ℝ := fun k => (A *ᵥ y) k / y k
    have h1 := kernel_adj_scale A i y hy z (fun _ _ => rfl) j
    have h2 := kernel_adj_scale A j y hy z (fun _ _ => rfl) i
    rw [← eval_treeW] at h1 h2
    have hsym : (Matrix.diagonal z - A).adjugate j i = (Matrix.diagonal z - A).adjugate i j := by
      have hM : (Matrix.diagonal z - A)ᵀ = Matrix.diagonal z - A := by
        rw [Matrix.transpose_sub, Matrix.diagonal_transpose, hA.eq]
      have hadj : (Matrix.diagonal z - A).adjugateᵀ = (Matrix.diagonal z - A).adjugate := by
        rw [Matrix.adjugate_transpose, hM]
      exact congrFun (congrFun hadj i) j
    have hcross : eval y (treeW A i) * t = eval y (treeW A j) * y i := by
      rw [← hyj, ← h1, hsym, h2]
    have hdiag := kernel_adj_diag A j y hy (kernelB A j y) (fun k hk => by simp [kernelB, hk])
    rw [← eval_treeW, ← eval_coordT, hyj] at hdiag
    have hdiag' : eval y (treeW A j) * t = eval y (coordT n) * (H + t • D).det := by
      rw [hdiag]
      congr 1
      exact hdet t
    calc
      t ^ 2 * eval y (treeW A i)
          = t * (eval y (treeW A i) * t) := by ring
      _ = t * (eval y (treeW A j) * y i) := by rw [hcross]
      _ = (eval y (treeW A j) * t) * y i := by ring
      _ = (eval y (coordT n) * (H + t • D).det) * y i := by rw [hdiag']
      _ = eval y (coordT n) * y i * (H + t • D).det := by ring

#print axioms tree_slice_identity
#print axioms kernel_chart

end SAC
