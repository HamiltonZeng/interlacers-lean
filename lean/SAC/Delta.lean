module

public import SAC.ChartData
public import SAC.Rayleigh
public import SAC.UnivarSOS
import all SAC.ChartData
public import Mathlib.Algebra.Polynomial.Derivative

open Matrix Polynomial

public section

namespace SAC

noncomputable def rayDelta {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (z : Fin n → ℝ) : ℝ :=
  let N := (dMat A z).map Polynomial.C + Matrix.single i i (Polynomial.X : Polynomial ℝ)
  let p := N.det
  let q := (B.map Polynomial.C * N.adjugate).trace
  q.eval 0 * p.derivative.eval 0 - p.eval 0 * q.derivative.eval 0

private lemma adj_update_mul_val {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i j k : Fin n) (c : R) :
    let N := M + Matrix.single i i c
    N.det * M.adjugate j k - M.det * N.adjugate j k =
      c * (M.adjugate j i * M.adjugate i k) := by
  intro N
  have hNM : N - M = Matrix.single i i c := by
    simp [N]
  have h_lhs : M.adjugate * (N - M) * N.adjugate =
      N.det • M.adjugate - M.det • N.adjugate := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M.adjugate N N.adjugate,
      Matrix.mul_adjugate, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have h_rhs : (M.adjugate * (N - M) * N.adjugate) j k =
      c * (M.adjugate j i * N.adjugate i k) := by
    rw [hNM, Matrix.mul_apply]
    have h1 : ∀ l, (M.adjugate * Matrix.single i i c) j l =
        if l = i then M.adjugate j i * c else 0 := by
      intro l
      rw [Matrix.mul_apply]
      by_cases hl : l = i
      · rw [hl]
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hr
          simp [Ne.symm hr]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · simp only [hl, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro r _
        simp [Ne.symm hl]
    simp_rw [h1]
    rw [Finset.sum_eq_single i]
    · simp [mul_comm, mul_assoc]
    · intro l _ hl
      simp [hl]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h_eq := congr_fun (congr_fun h_lhs j) k
  rw [h_rhs, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul] at h_eq
  rw [← h_eq]
  congr 2
  exact adjugate_add_single_row M i k c

private lemma rayleigh_identity_ring {R : Type} [CommRing R] {n : ℕ}
    (M B : Matrix (Fin n) (Fin n) R) (hM : M.IsSymm) (i : Fin n) (c : R) :
    let N := M + Matrix.single i i c
    let v := fun k => M.adjugate k i
    N.det * (B * M.adjugate).trace - M.det * (B * N.adjugate).trace =
      c * (v ⬝ᵥ B *ᵥ v) := by
  intro N v
  have hAdjSymm : M.adjugate.IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose, hM.eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have h_adj := adj_update_mul_val M i k j c
  dsimp only at h_adj
  have h_sym : M.adjugate i j = M.adjugate j i := by
    have := congr_fun (congr_fun hAdjSymm.eq j) i
    simpa [Matrix.transpose_apply] using this
  rw [mul_left_comm N.det, mul_left_comm M.det, ← mul_sub, h_adj, h_sym]
  dsimp only [v]
  rw [mul_left_comm (B j k) c, mul_comm (M.adjugate k i), ← mul_assoc (B j k),
    mul_comm (B j k), mul_assoc]

private lemma poly_deriv_eval_zero_of_eq_X_mul_C {p q : Polynomial ℝ} {c : ℝ}
    (h : p * Polynomial.C (q.eval 0) - Polynomial.C (p.eval 0) * q =
      Polynomial.X * Polynomial.C c) :
    q.eval 0 * p.derivative.eval 0 - p.eval 0 * q.derivative.eval 0 = c := by
  have hd := congr_arg Polynomial.derivative h
  have he := congr_arg (Polynomial.eval 0) hd
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, mul_zero, add_zero, zero_mul, zero_add, one_mul,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at he
  rw [mul_comm (q.eval 0)]
  exact he

private lemma dMat_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (z : Fin n → ℝ) : (dMat A z).IsSymm := by
  rw [Matrix.IsSymm, dMat, Matrix.transpose_sub, Matrix.diagonal_transpose, hA.eq]

theorem rayDelta_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (i : Fin n) (z : Fin n → ℝ) :
    rayDelta A B i z =
      (fun k => MvPolynomial.eval z (cofV A i k)) ⬝ᵥ B *ᵥ
        (fun k => MvPolynomial.eval z (cofV A i k)) := by
  unfold rayDelta
  dsimp only
  apply poly_deriv_eval_zero_of_eq_X_mul_C
  set M0 : Matrix (Fin n) (Fin n) ℝ := dMat A z
  set M : Matrix (Fin n) (Fin n) (Polynomial ℝ) := M0.map Polynomial.C
  set N : Matrix (Fin n) (Fin n) (Polynomial ℝ) := M + Matrix.single i i Polynomial.X
  set B' : Matrix (Fin n) (Fin n) (Polynomial ℝ) := B.map Polynomial.C
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm]
    ext r c
    simp only [M, Matrix.transpose_apply, Matrix.map_apply]
    congr 1
    have := congr_fun (congr_fun (dMat_isSymm A hA z).eq r) c
    simpa [M0, Matrix.transpose_apply] using this
  have hN_eval0 : N.map (Polynomial.evalRingHom 0) = M0 := by
    ext r c
    simp only [N, M, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply,
      Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  have hp0 : Polynomial.C (N.det.eval 0) = M.det := by
    have h1 : N.det.eval 0 = M0.det := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, hN_eval0]
    rw [h1, RingHom.map_det, RingHom.mapMatrix_apply]
  have hq0 : Polynomial.C ((B' * N.adjugate).trace.eval 0) = (B' * M.adjugate).trace := by
    have h1 : (B' * N.adjugate).trace.eval 0 = (B * M0.adjugate).trace := by
      have hmap : (B' * N.adjugate).map (Polynomial.evalRingHom 0) = B * M0.adjugate := by
        rw [Matrix.map_mul, ← RingHom.mapMatrix_apply (Polynomial.evalRingHom 0) N.adjugate,
          RingHom.map_adjugate, RingHom.mapMatrix_apply, hN_eval0]
        congr 1
        ext r c
        simp [B']
      rw [← hmap]
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, ← Polynomial.coe_evalRingHom, map_sum]
    rw [h1]
    have hmap : (B * M0.adjugate).map Polynomial.C = B' * M.adjugate := by
      rw [Matrix.map_mul, ← RingHom.mapMatrix_apply Polynomial.C M0.adjugate,
        RingHom.map_adjugate, RingHom.mapMatrix_apply]
    rw [← hmap]
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  rw [hp0, hq0]
  have hray := rayleigh_identity_ring M B' hM_symm i Polynomial.X
  dsimp only at hray
  rw [hray]
  congr 1
  have hv : ∀ k, M.adjugate k i = Polynomial.C (MvPolynomial.eval z (cofV A i k)) := by
    intro k
    rw [eval_cofV]
    have h := congr_fun (congr_fun (RingHom.map_adjugate Polynomial.C M0) k) i
    simpa [M, M0, RingHom.mapMatrix_apply] using h.symm
  simp only [dotProduct, Matrix.mulVec, hv, B', Matrix.map_apply, map_sum, map_mul]

end SAC

#print axioms SAC.rayDelta_eq
