module

public import SAC.ChartData
import all SAC.ChartData
public import Mathlib.Tactic.FieldSimp

public section

namespace SAC

open MvPolynomial Matrix

theorem kernelB_dense {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (hnz : ∀ k, cofV A i k ≠ 0)
    (hchart : ∀ x, eval x (coordT n) ≠ 0 → ∀ k,
      eval x (coordT n) * eval (kernelB A i x) (cofV A i k) =
      eval x (treeW A i) * x k) :
    coordT n * treeW A i ≠ 0 ∧
    ∀ p : MvPolynomial (Fin n) ℝ,
      (∀ x, eval x (coordT n) ≠ 0 → eval x (treeW A i) ≠ 0 →
        eval (kernelB A i x) p = 0) →
      p = 0 := by
  let C0 : MvPolynomial (Fin n) ℝ := X i * ∏ k : Fin n, cofV A i k
  have hC0_ne : C0 ≠ 0 := by
    refine mul_ne_zero (X_ne_zero i) ?_
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hnz k
  have hlift : ∀ z : Fin n → ℝ, eval z C0 ≠ 0 →
      ∃ x : Fin n → ℝ, eval x (coordT n) ≠ 0 ∧ eval x (treeW A i) ≠ 0 ∧
        kernelB A i x = z := by
    intro z hz
    have hzi : z i ≠ 0 := by
      intro h
      apply hz
      simp [C0, h]
    have hv : ∀ k, eval z (cofV A i k) ≠ 0 := by
      intro k hk
      apply hz
      simp only [C0, map_mul, eval_X, map_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) hk)
    let v : Fin n → ℝ := fun k => eval z (cofV A i k)
    let x : Fin n → ℝ := fun k => z i / v i * v k
    have hx_ne : ∀ k, x k ≠ 0 := fun k =>
      mul_ne_zero (div_ne_zero hzi (hv i)) (hv k)
    have hT : eval x (coordT n) ≠ 0 := by
      rw [eval_coordT]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => hx_ne k
    have hmv : dMat A z *ᵥ v = (dMat A z).det • Pi.single i 1 := by
      ext k
      have hmul : (dMat A z * (dMat A z).adjugate) k i =
          ((dMat A z).det • (1 : Matrix (Fin n) (Fin n) ℝ)) k i :=
        congrArg (fun M => M k i) (Matrix.mul_adjugate (dMat A z))
      have hv_eq : ∀ j, v j = (dMat A z).adjugate j i := fun j => eval_cofV A i j z
      have hlhs : (dMat A z *ᵥ v) k = (dMat A z * (dMat A z).adjugate) k i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hv_eq]
      rw [hlhs, hmul]
      by_cases hki : k = i
      · subst hki
        simp
      · simp [Matrix.one_apply_ne hki, Pi.single_eq_of_ne hki]
    have hK : kernelB A i x = z := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp only [kernelB, ↓reduceIte, x]
        exact div_mul_cancel₀ (z k) (hv k)
      · have hrow : (dMat A z *ᵥ v) k = 0 := by
          rw [hmv]
          simp [Pi.single_eq_of_ne hki]
        have hAv : (A *ᵥ v) k = z k * v k := by
          have hsub : (dMat A z *ᵥ v) k = z k * v k - (A *ᵥ v) k := by
            simp [dMat, Matrix.sub_mulVec, Matrix.mulVec_diagonal]
          linarith
        have hAx : (A *ᵥ x) k = z k * x k := by
          have hx_smul : x = (z i / v i) • v := rfl
          rw [hx_smul, Matrix.mulVec_smul]
          simp only [Pi.smul_apply, smul_eq_mul, hAv]
          ring
        simp only [kernelB, hki, ↓reduceIte, hAx]
        exact mul_div_cancel_right₀ (z k) (hx_ne k)
    have hW : eval x (treeW A i) ≠ 0 := by
      have hci := hchart x hT i
      rw [hK] at hci
      intro hW0
      rw [hW0, zero_mul] at hci
      exact mul_ne_zero hT (hv i) hci
    exact ⟨x, hT, hW, hK⟩
  constructor
  · intro hTW
    have h0 : C0 = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [map_zero]
      by_contra hz
      obtain ⟨x, hT, hW, _⟩ := hlift z hz
      have h := congrArg (eval x) hTW
      simp only [map_mul, map_zero] at h
      exact mul_ne_zero hT hW h
    exact hC0_ne h0
  · intro p hp
    have hCp : C0 * p = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [map_mul, map_zero]
      by_cases hz : eval z C0 = 0
      · rw [hz, zero_mul]
      · obtain ⟨x, hT, hW, hK⟩ := hlift z hz
        rw [← hK, hp x hT hW, mul_zero]
    exact (mul_eq_zero.mp hCp).resolve_left hC0_ne

#print axioms kernelB_dense

end SAC
