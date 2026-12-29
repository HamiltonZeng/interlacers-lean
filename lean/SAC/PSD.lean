module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import SAC.Rank

public section

namespace SAC

open Matrix

theorem psd_gram_rank {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (h : B.PosSemidef) :
    ∃ A : Matrix (Fin B.rank) (Fin n) ℝ, B = Aᵀ * A := by
  classical
  let hH := h.isHermitian
  let ev : Fin n → ℝ := hH.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let nz := {k : Fin n // ev k ≠ 0}
  have hcard : Fintype.card nz = B.rank := by
    convert hH.rank_eq_card_non_zero_eigs.symm
  let e : nz ≃ Fin B.rank := Fintype.equivFinOfCardEq hcard
  let M : Matrix nz (Fin n) ℝ :=
    diagonal (fun k : nz => Real.sqrt (ev k.1)) * (U.submatrix id Subtype.val)ᵀ
  let A : Matrix (Fin B.rank) (Fin n) ℝ := M.submatrix e.symm id
  refine ⟨A, ?_⟩
  have hspec : B = U * diagonal ev * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, ev, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  ext i j
  have hB : B i j = ∑ k : Fin n, U i k * ev k * U j k := by
    rw [hspec, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hM : (Mᵀ * M) i j = ∑ k : nz, U i k.1 * ev k.1 * U j k.1 := by
    rw [Matrix.mul_apply]
    simp only [M, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.submatrix_apply, id_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnn : 0 ≤ ev k.1 := h.eigenvalues_nonneg k.1
    rw [mul_comm (Real.sqrt (ev k.1)) (U i k.1), ← mul_assoc, mul_assoc (U i k.1),
      Real.mul_self_sqrt hnn]
  have hA : (Aᵀ * A) i j = (Mᵀ * M) i j := by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e.symm (fun k : nz => M k i * M k j)
  rw [hB, hA, hM]
  have hzero : ∑ k : {k : Fin n // ¬ ev k ≠ 0}, U i k.1 * ev k.1 * U j k.1 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : ev k.1 = 0 := not_not.mp k.2
    simp [hk]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin n => ev k ≠ 0)
    (fun k => U i k * ev k * U j k), hzero, add_zero]

#print axioms psd_gram_rank

end SAC
