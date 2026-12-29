module

public import SAC.ChartData
public import SAC.Rayleigh
public import SAC.PSD
public import Mathlib.Topology.Instances.Real.Lemmas

public section

namespace SAC

open Matrix Polynomial MvPolynomial

private noncomputable def yMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
  (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) -
    (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C

private lemma eval_yMat_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (yMat A).map (Polynomial.eval t) = 1 - t • A := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [yMat]
    ring
  · simp [yMat, hab]
    ring

private lemma cofV_eq_zero_imp_Y_adj_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i k : Fin n) (h : cofV A i k = 0) :
    (yMat A).adjugate k i = 0 := by
  have hY : (Polynomial.X : Polynomial ℝ) * (yMat A).adjugate k i = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
    by_cases ht : t = 0
    · simp [ht]
    · have hev : Polynomial.eval t ((yMat A).adjugate k i) = (1 - t • A).adjugate k i := by
        have hm := congrArg (fun N => N k i) (RingHom.map_adjugate (Polynomial.evalRingHom t) (yMat A))
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at hm
        rw [hm, eval_yMat_map]
      rw [hev]
      have h0 := eval_cofV A i k (fun _ => t⁻¹)
      rw [h, map_zero] at h0
      have hmat : dMat A (fun _ : Fin n => t⁻¹) = t⁻¹ • (1 - t • A) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp [dMat, mul_sub, inv_mul_cancel_left₀ ht]
        · simp [dMat, hab, inv_mul_cancel_left₀ ht]
      rw [hmat, Matrix.adjugate_smul] at h0
      simp only [Matrix.smul_apply, smul_eq_mul] at h0
      have h1 : (1 - t • A).adjugate k i = 0 :=
        (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ (inv_ne_zero ht))
      rw [h1, mul_zero]
  exact (mul_eq_zero.mp hY).resolve_left Polynomial.X_ne_zero

private lemma cofV_diag_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    cofV A i i ≠ 0 := by
  intro h
  have hY0 : (yMat A).adjugate i i = 0 := cofV_eq_zero_imp_Y_adj_eq_zero A i i h
  have hm := congrArg (fun N => N i i) (RingHom.map_adjugate (Polynomial.evalRingHom (0 : ℝ)) (yMat A))
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at hm
  rw [hY0, Polynomial.eval_zero, eval_yMat_map, zero_smul, sub_zero,
    Matrix.adjugate_one, Matrix.one_apply_eq] at hm
  exact zero_ne_one hm

private lemma cofV_edge_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n) (huv : A v u ≠ 0) : cofV A u v ≠ 0 := by
  by_cases hEq : v = u
  · subst hEq
    exact cofV_diag_ne_zero A v
  · intro h
    have hY0 : (yMat A).adjugate v u = 0 := cofV_eq_zero_imp_Y_adj_eq_zero A u v h
    have hmul : (yMat A * (yMat A).adjugate) v u = 0 := by
      rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply_ne hEq, smul_zero]
    have hAY : (Polynomial.X : Polynomial ℝ) * (A.map Polynomial.C * (yMat A).adjugate) v u = 0 := by
      have h1 : (yMat A * (yMat A).adjugate) v u =
          (yMat A).adjugate v u -
            (Polynomial.X : Polynomial ℝ) * (A.map Polynomial.C * (yMat A).adjugate) v u := by
        simp [yMat, sub_mul]
      rw [h1, hY0, zero_sub, neg_eq_zero] at hmul
      exact hmul
    have hAY0 : (A.map Polynomial.C * (yMat A).adjugate) v u = 0 :=
      (mul_eq_zero.mp hAY).resolve_left Polynomial.X_ne_zero
    have hadj : (yMat A).adjugate.map (Polynomial.eval (0 : ℝ)) = 1 := by
      have hm := RingHom.map_adjugate (Polynomial.evalRingHom (0 : ℝ)) (yMat A)
      simp only [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom] at hm
      rw [hm, eval_yMat_map, zero_smul, sub_zero, Matrix.adjugate_one]
    have hAev : (A.map Polynomial.C).map (Polynomial.eval (0 : ℝ)) = A := by
      ext a b
      simp
    have hprod : ((A.map Polynomial.C * (yMat A).adjugate).map (Polynomial.evalRingHom (0 : ℝ))) v u =
        A v u := by
      rw [Matrix.map_mul]
      simp only [Polynomial.coe_evalRingHom, hAev, hadj, Matrix.mul_one]
    simp only [Matrix.map_apply, Polynomial.coe_evalRingHom] at hprod
    rw [hAY0, Polynomial.eval_zero] at hprod
    exact huv hprod.symm

private lemma cofV_trans_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u l v : Fin n) (hul : cofV A u l ≠ 0) (hlv : cofV A l v ≠ 0) :
    cofV A u v ≠ 0 := by
  intro huv
  let M := dPoly A
  let N := M + Matrix.single l l (1 : MvPolynomial (Fin n) ℝ)
  have hN0 : N.adjugate v u = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    have hm := congrArg (fun K => K v u) (RingHom.map_adjugate (MvPolynomial.eval z) N)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hm
    rw [hm]
    have hNmap : N.map (MvPolynomial.eval z) = dMat A (Function.update z l (z l + 1)) := by
      ext r c
      simp only [N, M, dPoly.eq_def, dMat.eq_def, Matrix.map_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.diagonal_apply, Matrix.single_apply, map_add, map_sub,
        MvPolynomial.eval_C]
      by_cases hrc : r = c
      · subst hrc
        by_cases hrl : r = l
        · subst hrl
          simp [Function.update_self]
          ring
        · simp [Function.update_of_ne hrl, Ne.symm hrl]
      · have hne : ¬ (l = r ∧ l = c) := fun ⟨h1, h2⟩ => hrc (h1.symm.trans h2)
        simp [hrc, hne]
    rw [hNmap, ← eval_cofV A u v (Function.update z l (z l + 1)), huv, map_zero]
  have hupd := SAC.adj_update_mul M l v u
  dsimp only at hupd
  simp only [M, ← cofV.eq_def] at hupd
  rw [huv, hN0, mul_zero, mul_zero, sub_zero] at hupd
  rcases mul_eq_zero.mp hupd.symm with h1 | h2
  · exact hlv h1
  · exact hul h2

theorem cofV_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ a b : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) a b)
    (i k : Fin n) : cofV A i k ≠ 0 := by
  have hrec : ∀ {a b : Fin n}, Relation.ReflTransGen (fun u v => A v u ≠ 0) a b →
      cofV A a b ≠ 0 := by
    intro a b hab
    induction hab with
    | refl => exact cofV_diag_ne_zero A a
    | tail _ hbc ih => exact cofV_trans_ne_zero A _ _ _ ih (cofV_edge_ne_zero A _ _ hbc)
  exact hrec (hc i k)

#print axioms cofV_ne_zero

end SAC
