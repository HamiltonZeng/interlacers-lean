import Revision.Slice
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Revision
open Matrix SAC MvPolynomial
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

private theorem functional_eval (f : Mat →ₗ[ℝ] ℝ)
    (P : Fin n → Fin n → MvPolynomial (Fin n) ℝ)
    (M : (Fin n → ℝ) → Mat) (he : ∀ z i j, eval z (P i j) = M z i j) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ z, eval z p = f (M z) := by
  refine ⟨∑ i, ∑ j, P i j * C (f (Matrix.single i j 1)), ?_⟩
  intro z
  conv => rhs; rw [matrix_eq_sum_single (M z)]
  simp only [map_sum, map_mul, eval_C, he]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have e : Matrix.single i j (M z i j) = M z i j • (Matrix.single i j 1 : Mat) := by
    ext a b
    simp [Matrix.single_apply]
  rw [e, map_smul, smul_eq_mul]

-- No parametrization of the smooth locus is necessary. The difference
-- of two scaled adjugates gives a rank-one matrix on the kernel chart.
theorem rank_one_mem (A : Mat) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (i : Fin n) (S : Submodule ℝ Mat)
    (hs : ∀ z, Positive z → (dMat A z).adjugate ∈ S) (x : Fin n → ℝ) :
    vecMulVec x x ∈ S := by
  by_contra h
  obtain ⟨f,hf,hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have zero (Y : Mat) (hy : Y ∈ S) : f Y = 0 := by
    have : f Y ∈ S.map f := ⟨Y, hy, rfl⟩
    rwa [hfS, Submodule.mem_bot] at this
  obtain ⟨P,hP⟩ := functional_eval f (fun j k => cofV A k j)
    (fun z => (dMat A z).adjugate) (fun z j k => eval_cofV A k j z)
  have van : P = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite _)
    intro z hz
    rw [hP, zero _ (hs z (fun j => hz j (Set.mem_univ j))), map_zero]
  have allz (z) : f (dMat A z).adjugate = 0 := by rw [← hP, van, map_zero]
  have cross (z) : f (vecMulVec (col A i z) (col A i z)) = 0 := by
    let w := Function.update z i (z i + 1)
    have shift : dMat A w = dMat A z + Matrix.single i i 1 := by
      ext j k
      by_cases e : j = i <;> by_cases g : k = i <;>
        simp [w, dMat, diagonal_apply, Matrix.single_apply, e, g] <;> grind
    have sym : (dMat A z).adjugate.IsSymm := by
      rw [Matrix.IsSymm, Matrix.adjugate_transpose, dMat, ((isSymm_diagonal z).sub ha).eq]
    have eq : vecMulVec (col A i z) (col A i z) =
        (dMat A w).det • (dMat A z).adjugate - (dMat A z).det • (dMat A w).adjugate := by
      ext j k
      simp only [vecMulVec_apply, col, eval_cofV, shift, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [show (dMat A z).adjugate k i = (dMat A z).adjugate i k from
        congrFun (congrFun sym.eq i) k]
      exact (adj_update_mul (dMat A z) i j k).symm
    rw [eq, map_sub, map_smul, map_smul, allz, allz, smul_zero, smul_zero, sub_zero]
  obtain ⟨Q,hQ⟩ := functional_eval f (fun j k => X j * X k)
    (fun z => vecMulVec z z) (fun z j k => by simp [vecMulVec_apply])
  have hn := (kernelB_dense A i (cofV_ne_zero A hc i) (kernel_chart A i)).1
  have vanish : coordT n * treeW A i * Q = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_mul, map_zero]
    by_cases ht : eval z (coordT n) = 0
    · simp [ht]
    by_cases hw : eval z (treeW A i) = 0
    · simp [hw]
    have eq : eval z (treeW A i) • z = eval z (coordT n) • col A i (kernelB A i z) :=
      funext fun k => (kernel_chart A i z ht k).symm
    have sq (c : ℝ) (y : Fin n → ℝ) : f (vecMulVec (c • y) (c • y)) =
        c^2 * f (vecMulVec y y) := by
      have e : vecMulVec (c • y) (c • y) = c^2 • vecMulVec y y := by
        ext j k
        simp [vecMulVec_apply]
        ring
      rw [e, map_smul, smul_eq_mul]
    have e := sq (eval z (treeW A i)) z
    rw [eq, sq, cross, mul_zero] at e
    rw [hQ, (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 hw), mul_zero]
  apply hf
  rw [← hQ, (mul_eq_zero.mp vanish).resolve_left hn, map_zero]
#print axioms rank_one_mem
end Revision
