module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

public section

namespace SAC

open Matrix Polynomial
open scoped ComplexOrder

theorem pencil_splits {n : ℕ} (H D : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) (hD : D.PosSemidef)
    (q : Polynomial ℝ) (hq : q ≠ 0)
    (heval : ∀ z : ℂ, (q.map Complex.ofRealHom).eval z = (H + z • D).det) :
    q.Splits := by
  have hsplitsC : (q.map Complex.ofRealHom).Splits := IsAlgClosed.splits _
  refine Polynomial.Splits.of_splits_map Complex.ofRealHom hsplitsC ?_
  intro z hz
  have hdet : (H + z • D).det = 0 := by
    rw [← heval z]
    have hqC_ne : q.map Complex.ofRealHom ≠ 0 := by
      simpa [Polynomial.map_eq_zero_iff Complex.ofRealHom.injective] using hq
    exact (Polynomial.mem_roots hqC_ne).mp hz
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hlin : H *ᵥ v + z • (D *ᵥ v) = 0 := by
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using hv
  have hdot : star v ⬝ᵥ (H *ᵥ v) + z * (star v ⬝ᵥ (D *ᵥ v)) = 0 := by
    have h0 : star v ⬝ᵥ (H *ᵥ v + z • (D *ᵥ v)) = 0 := by
      rw [hlin, dotProduct_zero]
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using h0
  have hH_im : (star v ⬝ᵥ (H *ᵥ v)).im = 0 :=
    (Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hH) v
  have hD_im : (star v ⬝ᵥ (D *ᵥ v)).im = 0 :=
    (Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hD.isHermitian) v
  have hmul_im : z.im = 0 ∨ (star v ⬝ᵥ (D *ᵥ v)).re = 0 := by
    have him := congrArg Complex.im hdot
    simpa [Complex.add_im, Complex.mul_im, hH_im, hD_im] using him
  have hzim : z.im = 0 := by
    by_contra hne
    have hDre : (star v ⬝ᵥ (D *ᵥ v)).re = 0 := hmul_im.resolve_left hne
    have hDdot : star v ⬝ᵥ (D *ᵥ v) = 0 := by
      apply Complex.ext
      · exact hDre
      · exact hD_im
    have hDv : D *ᵥ v = 0 := hD.dotProduct_mulVec_zero_iff.mp hDdot
    have hHv : H *ᵥ v = 0 := by
      simpa [hDv] using hlin
    have hall : ∀ w : ℂ, (q.map Complex.ofRealHom).eval w = 0 := by
      intro w
      rw [heval w]
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨v, hv_ne, ?_⟩
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, hHv, hDv]
    have hqC : q.map Complex.ofRealHom = 0 := by
      apply Polynomial.funext
      intro w
      simpa using hall w
    have hq0 : q = 0 := by
      exact (Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp hqC
    exact hq hq0
  refine ⟨z.re, ?_⟩
  apply Complex.ext
  · simp
  · simp [hzim]

#print axioms pencil_splits

private lemma isHermitian_map_ofReal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : (A.map Complex.ofReal).IsHermitian := by
  ext i j
  have hij : A j i = A i j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA i) j
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, hij]

private lemma posSemidef_map_ofReal {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosSemidef) : (D.map Complex.ofReal).PosSemidef := by
  have hDℂ_herm : (D.map Complex.ofReal).IsHermitian :=
    isHermitian_map_ofReal hD.isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hDℂ_herm, fun v => ?_⟩
  let u : Fin n → ℝ := fun i => (v i).re
  let w : Fin n → ℝ := fun i => (v i).im
  have him : (star v ⬝ᵥ ((D.map Complex.ofReal) *ᵥ v)).im = 0 :=
    (Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hDℂ_herm) v
  have hre : (star v ⬝ᵥ ((D.map Complex.ofReal) *ᵥ v)).re =
      star u ⬝ᵥ (D *ᵥ u) + star w ⬝ᵥ (D *ᵥ w) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.map_apply, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, star_trivial,
      zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add, u, w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hD_dot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hD).2
  have hnonneg : 0 ≤ star u ⬝ᵥ (D *ᵥ u) + star w ⬝ᵥ (D *ᵥ w) :=
    add_nonneg (hD_dot u) (hD_dot w)
  rw [Complex.le_def]
  exact ⟨by simpa [hre] using hnonneg, by simpa using him.symm⟩

theorem pencil_splits_real {n : ℕ} (H D : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (hD : D.PosSemidef)
    (q : Polynomial ℝ) (hq : q ≠ 0)
    (heval : ∀ t : ℝ, q.eval t = (H + t • D).det) :
    q.Splits := by
  let M : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    Matrix.of fun i j => Polynomial.C (H i j) + Polynomial.X * Polynomial.C (D i j)
  have hp_real : ∀ t : ℝ, M.det.eval t = (H + t • D).det := by
    intro t
    change (Polynomial.evalRingHom t) M.det = (H + t • D).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M]
    exact mul_comm _ _
  have hqp : q = M.det := by
    apply Polynomial.funext
    intro t
    rw [heval t, hp_real t]
  have hevalℂ : ∀ z : ℂ,
      (q.map Complex.ofRealHom).eval z =
        (H.map Complex.ofReal + z • D.map Complex.ofReal).det := by
    intro z
    rw [hqp, Polynomial.eval_map]
    change (Polynomial.eval₂RingHom Complex.ofRealHom z) M.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M]
    exact mul_comm _ _
  exact pencil_splits (H.map Complex.ofReal) (D.map Complex.ofReal)
    (isHermitian_map_ofReal hH) (posSemidef_map_ofReal hD) q hq hevalℂ

#print axioms pencil_splits_real

end SAC
