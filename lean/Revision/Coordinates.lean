import Revision.Determinant

namespace Revision
noncomputable section
open Matrix Module SAC
variable {d : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]

def coord (e : (Fin d → ℝ) ≃ₗ[ℝ] E) (M : Form E) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.toBilin'.symm (M.compl₁₂ e.toLinearMap e.toLinearMap)

theorem coord_eval (e : (Fin d → ℝ) ≃ₗ[ℝ] E) (M : Form E) (x y : Fin d → ℝ) :
    x ⬝ᵥ coord e M *ᵥ y = M (e x) (e y) := by
  rw [← Matrix.toBilin'_apply',coord,LinearEquiv.apply_symm_apply]
  rfl

theorem coord_pd (e : (Fin d → ℝ) ≃ₗ[ℝ] E) (M : Form E) (hm : Definite M) :
    (coord e M).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    have h := hm.1 (e (Pi.single j 1)) (e (Pi.single i 1))
    rw [← coord_eval,← coord_eval, mulVec_single_one, mulVec_single_one,
      single_one_dotProduct,single_one_dotProduct] at h
    exact h
  · intro x hx
    rw [star_trivial, coord_eval]
    apply lt_of_le_of_ne (hm.2.1 _)
    intro h
    exact hx (e.injective ((hm.2.2 _ h.symm).trans (map_zero e).symm))

theorem normalized_basis [FiniteDimensional ℝ E] (M : Form E) (hm : Definite M)
    (dim : finrank ℝ E = d) :
    ∃ e : (Fin d → ℝ) ≃ₗ[ℝ] E, coord e M = 1 := by
  let u : (Fin d → ℝ) ≃ₗ[ℝ] E :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using dim.symm)
  let H := coord u M
  have pd : H.PosDef := coord_pd u M hm
  obtain ⟨R,hr⟩ := psd_gram_rank H pd.posSemidef
  have rhs : H.rank = d := by rw [Matrix.rank_of_isUnit _ pd.isUnit,Fintype.card_fin]
  let f := Matrix.mulVecLin R
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra ne
    have hpos : 0 < x ⬝ᵥ H *ᵥ x := by simpa using pd.dotProduct_mulVec_pos ne
    change R *ᵥ x = 0 at hx
    rw [hr, ← mulVec_mulVec, hx,mulVec_zero,dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  have surj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [rhs])).mp inj
  let v := (LinearEquiv.ofBijective f ⟨inj,surj⟩).symm
  let perm := finCongr rhs
  let w : (Fin d → ℝ) ≃ₗ[ℝ] (Fin H.rank → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ perm
  let e := (w.trans v).trans u
  have dot (x y : Fin d → ℝ) : x ⬝ᵥ coord e M *ᵥ y = x ⬝ᵥ y := by
    rw [coord_eval]
    change M (u (v (w x))) (u (v (w y))) = _
    rw [← coord_eval]
    change v (w x) ⬝ᵥ H *ᵥ v (w y) = _
    have back (a) : R *ᵥ v a = a := (LinearEquiv.ofBijective f ⟨inj,surj⟩).apply_symm_apply _
    rw [congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M *ᵥ v (w y)) hr, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,back,back]
    exact Equiv.sum_comp perm (fun i => x i * y i)
  refine ⟨e,?_⟩
  ext i j
  simpa [Pi.single_apply,Matrix.one_apply,eq_comm] using dot (Pi.single i 1) (Pi.single j 1)

#print axioms normalized_basis
end
end Revision
