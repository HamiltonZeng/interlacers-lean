import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Revision
open Matrix Module
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

-- Every independent upper-triangular coordinate on the active rows
-- can be read out by polarizing the images of rank-one matrices.
theorem projected_lower (s : Finset (Fin n)) (L : E →ₗ[ℝ] Mat)
    (h : ∀ x : Fin n → ℝ, ∃ v, ∀ i ∈ s, ∀ j, L v i j = x i * x j) :
    n*s.card - s.card.choose 2 ≤ finrank ℝ E := by
  classical
  let T := (s ×ˢ (Finset.univ : Finset (Fin n))) \
    ((s ×ˢ s).filter fun p => p.1 < p.2)
  have count : T.card = n*s.card - s.card.choose 2 := by
    have sub : ((s ×ˢ s).filter fun p => p.1 < p.2) ⊆
        s ×ˢ (Finset.univ : Finset (Fin n)) := by
      intro p hp
      simp at hp ⊢
      exact hp.1.1
    rw [show T = _ from rfl, Finset.card_sdiff_of_subset sub, Finset.card_product,
        Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  let P : E →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun v p => L v p.val.1 p.val.2
      map_add' := by intro a b; ext; simp
      map_smul' := by intro c a; ext; simp }
  have row (p : T) : p.val.1 ∈ s := (Finset.mem_product.mp
    (Finset.mem_sdiff.mp p.property).1).1
  have ord (p : T) (h2 : p.val.2 ∈ s) : p.val.2 ≤ p.val.1 :=
    le_of_not_gt fun he => (Finset.mem_sdiff.mp p.property).2
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨row p,h2⟩,he⟩)
  have get (x : Fin n → ℝ) : (fun p : T => x p.val.1 * x p.val.2) ∈ LinearMap.range P := by
    obtain ⟨v,hv⟩ := h x
    exact ⟨v, funext fun p => hv _ (row p) _⟩
  have unit (p : T) : Pi.single p (1:ℝ) ∈ LinearMap.range P := by
    let a : Fin n → ℝ := fun i => if i = p.val.1 then 1 else 0
    let b : Fin n → ℝ := fun i => if i = p.val.2 then 1 else 0
    by_cases diag : p.val.1 = p.val.2
    · convert get a using 1
      funext q
      by_cases eq : q = p
      · subst q; simp [a,diag]
      · rw [Pi.single_eq_of_ne eq]
        simp only [a]
        have ne : q.val.1 ≠ p.val.1 ∨ q.val.2 ≠ p.val.1 := by
          by_contra! hq
          exact eq (Subtype.ext (Prod.ext hq.1 (hq.2.trans diag)))
        rcases ne with ne | ne <;> simp [ne]
    have m := (LinearMap.range P).sub_mem
      ((LinearMap.range P).sub_mem (get (a+b)) (get a)) (get b)
    convert m using 1
    funext q
    by_cases eq : q = p
    · subst q; norm_num [a,b,diag, Ne.symm diag]
    rw [Pi.single_eq_of_ne eq]
    have off : ¬(q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) :=
      fun e => eq (Subtype.ext (Prod.ext e.1 e.2))
    have rev : ¬(q.val.1 = p.val.2 ∧ q.val.2 = p.val.1) := by
      rintro ⟨h1,h2⟩
      have hp := ord p (h1 ▸ row q)
      have hq := ord q (h2.symm ▸ row p)
      exact diag (le_antisymm (by simpa [h1,h2] using hq) hp)
    simp only [a,b,Pi.sub_apply,Pi.add_apply]
    split_ifs <;> norm_num <;> grind
  have onto : Function.Surjective P := by
    intro y
    have ey : y = ∑ p : T, y p • Pi.single p (1:ℝ) := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply]
    change y ∈ LinearMap.range P
    rw [ey]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (unit p)
  have bound := LinearMap.finrank_le_finrank_of_surjective onto
  simpa [Module.finrank_pi, count] using bound
#print axioms projected_lower
theorem matrix_lower (B : Mat) (L : E →ₗ[ℝ] Mat)
    (h : ∀ x : Fin n → ℝ, B * vecMulVec x x ∈ LinearMap.range L) :
    n*B.rank - B.rank.choose 2 ≤ finrank ℝ E := by
  classical
  obtain ⟨V,U,e,_,hu,eq⟩ := B.exists_rank_normal_form
  let s := Finset.univ.image (fun j : Fin B.rank => e.symm (Sum.inl j))
  have count : s.card = B.rank := by
    unfold s
    rw [Finset.card_image_of_injective]
    · simp
    · exact e.symm.injective.comp Sum.inl_injective
  let P : E →ₗ[ℝ] Mat :=
    { toFun := fun v => V * L v * U⁻¹ᵀ
      map_add' := by intro a b; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intro c v; simp }
  rw [← count]
  apply projected_lower s P
  intro x
  obtain ⟨v,hv⟩ := h (U *ᵥ x)
  refine ⟨v, ?_⟩
  intro i hi j
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
  change (V * L v * U⁻¹ᵀ) _ _ = _
  rw [hv, mul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
    mulVec_mulVec x U⁻¹ U, U.nonsing_inv_mul ((isUnit_iff_isUnit_det U).mp hu), one_mulVec,
    mulVec_mulVec, mulVec_mulVec, eq, vecMulVec_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, e.apply_symm_apply]
  rw [Finset.sum_eq_single (e.symm (Sum.inl k))]
  · simp
  · intro l _ hne
    have hne' : Sum.inl k ≠ e l := by
      intro he
      exact hne (by rw [he,e.symm_apply_apply])
    cases h : e l with
    | inl j =>
      have ne : k ≠ j := fun he => hne' (by rw [h,he])
      simp [ne]
    | inr j => simp
  · simp
#print axioms matrix_lower
end Revision
