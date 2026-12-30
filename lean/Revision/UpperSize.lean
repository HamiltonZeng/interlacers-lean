import Revision.Size

namespace Revision
open Matrix Module
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

-- Symmetric active rows have only one independent coordinate per
-- unordered pair in the overlap. The remaining rows vanish.
theorem projected_upper (s : Finset (Fin n)) (L : E →ₗ[ℝ] Mat)
    (inj : Function.Injective L)
    (hz : ∀ x, ∀ i ∉ s, ∀ j, L x i j = 0)
    (sym : ∀ x, ∀ i ∈ s, ∀ j ∈ s, L x i j = L x j i) :
    finrank ℝ E ≤ n*s.card - s.card.choose 2 := by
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
  have pinj : Function.Injective P := by
    intro x y h
    apply inj
    ext i j
    by_cases hi : i ∈ s
    · by_cases e : j ∈ s ∧ i < j
      · rw [sym x i hi j e.1, sym y i hi j e.1]
        exact congrFun h ⟨(j,i),by simp [T,e.1,not_lt.mpr e.2.le]⟩
      · exact congrFun h ⟨(i,j),by simp [T,hi]; exact fun hj => le_of_not_gt fun lt => e ⟨hj,lt⟩⟩
    · rw [hz x i hi,hz y i hi]
  simpa [Module.finrank_pi, count] using LinearMap.finrank_le_finrank_of_injective pinj

theorem matrix_upper (B : Mat) (L : E →ₗ[ℝ] Mat)
    (inj : Function.Injective L) (rep : ∀ x, ∃ S : Mat, S.IsSymm ∧ L x = B * S) :
    finrank ℝ E ≤ n*B.rank - B.rank.choose 2 := by
  classical
  obtain ⟨V,U,e,hv,hu,eq⟩ := B.exists_rank_normal_form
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
  have pinj : Function.Injective P := by
    intro x y he
    have cancel (w : E) : V⁻¹ * P w * Uᵀ = L w := by
      change V⁻¹ * (V * L w * U⁻¹ᵀ) * Uᵀ = L w
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, V.nonsing_inv_mul
        ((isUnit_iff_isUnit_det _).mp hv), Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, U.mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp hu),
        transpose_one, Matrix.mul_one]
    apply inj
    rw [← cancel x,← cancel y,he]
  have normal (x : E) : ∃ H : Mat, H.IsSymm ∧ ∀ i j,
      P x i j = if i ∈ s then H i j else 0 := by
    obtain ⟨S,hs,he⟩ := rep x
    let H := U⁻¹ * S * U⁻¹ᵀ
    have hh : H.IsSymm := by
      unfold H
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hs.eq, Matrix.mul_assoc]
    refine ⟨H,hh,?_⟩
    have id : P x = (V * B * U) * H := by
      change V * L x * U⁻¹ᵀ = _ * (U⁻¹ * S * U⁻¹ᵀ)
      rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc (V * B * U),
        ← Matrix.mul_assoc (V * B * U), Matrix.mul_assoc (V * B) U U⁻¹,
        U.mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]
    intro i j
    rw [id,eq,Matrix.mul_apply]
    cases h : e i with
    | inl k =>
      have hi : i ∈ s := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by rw [← h,e.symm_apply_apply]⟩
      rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp [h]
      · intro l _ hne
        simp only [Matrix.submatrix_apply,h]
        cases hl : e l with
        | inl m =>
          have ne : k ≠ m := fun e' => hne (e.injective (by rw [hl,h,e']))
          simp [ne]
        | inr => simp
      · simp
    | inr k =>
      have hi : i ∉ s := by
        intro hi
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
        rw [← hj,e.apply_symm_apply] at h
        contradiction
      rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro l _
      simp only [Matrix.submatrix_apply,h]
      cases e l <;> simp
  rw [← count]
  apply projected_upper s P pinj
  · intro x i hi j
    obtain ⟨_,_,he⟩ := normal x
    simp [he,hi]
  · intro x i hi j hj
    obtain ⟨H,hH,he⟩ := normal x
    rw [he,he,ite_eq_left hi,ite_eq_left hj]
    exact congrFun (congrFun hH.eq j) i

#print axioms matrix_upper
end Revision
