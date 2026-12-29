module

public import SAC.ChartData
public import SAC.Pencil

public section

namespace SAC

open Matrix

private def maskEntry {n : ℕ} (j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (((M.updateRow j (Pi.single j 1))ᵀ).updateRow j (Pi.single j 1))ᵀ

private lemma maskEntry_apply {n : ℕ} (j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) :
    maskEntry j M r c =
      if r = j ∧ c = j then 1
      else if r = j ∨ c = j then 0
      else M r c := by
  unfold maskEntry
  simp only [transpose_apply]
  by_cases hc : c = j
  · subst hc
    simp only [updateRow_self, Pi.single_apply]
    by_cases hr : r = c
    · subst hr; simp
    · simp [hr]
  · simp only [updateRow_ne hc, transpose_apply]
    by_cases hr : r = j
    · subst hr
      simp [hc]
    · simp [hr, hc]

private lemma adjugate_diag_eq_det_maskEntry {n : ℕ} (j : Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    M.adjugate j j = (maskEntry j M).det := by
  let M₁ : Matrix (Fin n) (Fin n) ℝ := M.updateRow j (Pi.single j 1)
  have h1 : M.adjugate j j = M₁.det := by
    simpa [M₁] using Matrix.adjugate_apply M j j
  have h2 : M₁.adjugate j j = M₁.det := by
    have hidem : M₁.updateRow j (Pi.single j 1) = M₁ := by
      ext r c
      by_cases hr : r = j
      · subst hr; simp [M₁]
      · simp [M₁, hr]
    rw [Matrix.adjugate_apply, hidem]
  have h3 : M₁.adjugate j j = (M₁ᵀ).adjugate j j := by
    rw [← Matrix.adjugate_transpose]
    rfl
  have h4 : (M₁ᵀ).adjugate j j = ((M₁ᵀ).updateRow j (Pi.single j 1)).det := by
    exact Matrix.adjugate_apply (M₁ᵀ) j j
  rw [h1, ← h2, h3, h4, ← Matrix.det_transpose]
  rfl

private lemma maskEntry_isHermitian {n : ℕ} (j : Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    (maskEntry j M).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, star_trivial, maskEntry_apply]
  by_cases hrc : r = j ∧ c = j
  · simp [hrc]
  · by_cases hor : r = j ∨ c = j
    · have hrc' : ¬ (c = j ∧ r = j) := fun ⟨h1, h2⟩ => hrc ⟨h2, h1⟩
      have hor' : c = j ∨ r = j := hor.symm
      simp [hrc, hrc', hor, hor']
    · have hrc' : ¬ (c = j ∧ r = j) := fun ⟨h1, h2⟩ => hrc ⟨h2, h1⟩
      have hor' : ¬ (c = j ∨ r = j) := fun h => hor h.symm
      simp [hrc, hrc', hor, hor']
      exact congrFun (congrFun hM r) c

private lemma dMat_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (z : Fin n → ℝ) : (dMat A z).IsSymm := by
  unfold dMat
  ext r c
  simp only [transpose_apply]
  have hArc : A c r = A r c := congrFun (congrFun hA r) c
  by_cases hrc : r = c
  · subst hrc; simp
  · have hcr : c ≠ r := Ne.symm hrc
    simp [hrc, hcr, hArc]

private lemma update_split {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    Function.update x j t = Function.update x j 0 + t • Pi.single j 1 := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

theorem kernel_pencil {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (j : Fin n) (x : Fin n → ℝ) (hx : ∀ k, x k ≠ 0)
    (hsgn : ∀ k, k ≠ j → 0 ≤ A k j / x k) :
    ∃ H D : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian ∧ D.PosSemidef ∧
      ∀ t : ℝ, (dMat A (kernelB A j (Function.update x j t))).adjugate j j =
        (H + t • D).det := by
  let _ := hx
  let x0 : Fin n → ℝ := Function.update x j 0
  let H : Matrix (Fin n) (Fin n) ℝ := maskEntry j (dMat A (kernelB A j x0))
  let d : Fin n → ℝ := fun k => if k = j then 0 else A k j / x k
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  refine ⟨H, D, ?_, ?_, ?_⟩
  · exact maskEntry_isHermitian j _ (dMat_isSymm A hA _)
  · apply Matrix.PosSemidef.diagonal
    intro k
    by_cases hk : k = j
    · simp [d, hk]
    · simp [d, hk, hsgn k hk]
  · intro t
    rw [adjugate_diag_eq_det_maskEntry]
    congr 1
    ext r c
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [H, D, maskEntry_apply, Matrix.diagonal_apply]
    by_cases hrj : r = j
    · subst hrj
      by_cases hcj : c = r
      · subst hcj; simp [d]
      · simp [hcj, Ne.symm hcj]
    · by_cases hcj : c = j
      · subst hcj
        simp [hrj]
      · simp only [hrj, hcj, and_self, or_self, ↓reduceIte]
        unfold dMat
        simp only [Matrix.sub_apply, Matrix.diagonal_apply]
        by_cases hrc : r = c
        · subst hrc
          simp only [↓reduceIte, x0, d, hrj]
          unfold kernelB
          simp only [hrj, ↓reduceIte, Function.update_of_ne hrj]
          have hmv : (A *ᵥ Function.update x j t) r = (A *ᵥ Function.update x j 0) r + t * A r j := by
            rw [update_split, Matrix.mulVec_add, Matrix.mulVec_smul]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            congr 1
            have hsingle : (A *ᵥ Pi.single j (1 : ℝ)) r = A r j := by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            rw [hsingle]
          rw [hmv, add_div, mul_div_assoc]
          ring
        · simp [hrc]

end SAC

#print axioms SAC.kernel_pencil
