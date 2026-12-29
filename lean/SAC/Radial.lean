module

public import SAC.UnivarSOS
public import SAC.Rank
public import Mathlib.Algebra.MvPolynomial.Funext

public section

namespace SAC

open scoped Matrix BigOperators

private noncomputable def radialPoly {n : ℕ} (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X) p

private lemma eval_radialPoly {n : ℕ} (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    (radialPoly x p).eval t = MvPolynomial.eval (t • x) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [radialPoly]
  | add p q hp hq =>
    simp only [radialPoly, MvPolynomial.eval₂_add, Polynomial.eval_add, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [radialPoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      map_mul, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul] at hp ⊢
    rw [hp]
    ring

private lemma coeff_zero_radialPoly {n : ℕ} (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    (radialPoly x p).coeff 0 = MvPolynomial.eval 0 p := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_radialPoly, zero_smul]

private lemma exists_dotProduct_coeff_one_radialPoly {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    ∃ v : Fin n → ℝ, ∀ x : Fin n → ℝ, (radialPoly x p).coeff 1 = v ⬝ᵥ x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun x => ?_⟩
    simp [radialPoly]
  | add p q hp hq =>
    rcases hp with ⟨vp, hvp⟩
    rcases hq with ⟨vq, hvq⟩
    refine ⟨vp + vq, fun x => ?_⟩
    simp only [radialPoly, MvPolynomial.eval₂_add, Polynomial.coeff_add]
    rw [← radialPoly, ← radialPoly, hvp x, hvq x, add_dotProduct]
  | mul_X p i _ =>
    refine ⟨fun k => if k = i then MvPolynomial.eval 0 p else 0, fun x => ?_⟩
    have hmul : radialPoly x (p * MvPolynomial.X i) =
        (radialPoly x p * Polynomial.C (x i)) * Polynomial.X := by
      simp [radialPoly, mul_assoc]
    rw [hmul, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, coeff_zero_radialPoly]
    simp [dotProduct]

private lemma eval_one_eq_coeff_one {q : Polynomial ℝ}
    (hdeg : q.natDegree ≤ 1) (h0 : q.coeff 0 = 0) :
    q.eval 1 = q.coeff 1 := by
  rw [Polynomial.eval_eq_sum_range]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with hd | hd
  · rw [hd]
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, h0]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rw [hd]
    simp [Finset.sum_range_succ, h0]

theorem polynomial_sos_rigidity {n m : ℕ}
    (L : Fin m → MvPolynomial (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsSymm)
    (hsos : ∀ x : Fin n → ℝ,
      (∑ j, (MvPolynomial.eval x (L j)) ^ 2) = x ⬝ᵥ B *ᵥ x) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ,
      B = Aᵀ * A ∧ B.rank ≤ m ∧
      ∀ x : Fin n → ℝ, ∀ j, MvPolynomial.eval x (L j) = (A *ᵥ x) j := by
  have hzero : ∀ j : Fin m, MvPolynomial.eval 0 (L j) = 0 := by
    have h0 := hsos 0
    simp only [Matrix.mulVec_zero, dotProduct_zero] at h0
    have hsq : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        (MvPolynomial.eval 0 (L j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h0
    intro j
    exact sq_eq_zero_iff.mp (hsq j (Finset.mem_univ j))
  have heval_eq_coeff1 : ∀ x : Fin n → ℝ, ∀ j : Fin m,
      MvPolynomial.eval x (L j) = (radialPoly x (L j)).coeff 1 := by
    intro x j
    have hpoly : (∑ k : Fin m, (radialPoly x (L k)) ^ 2) =
        Polynomial.C (x ⬝ᵥ B *ᵥ x) * Polynomial.X ^ 2 := by
      apply Polynomial.funext
      intro t
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        eval_radialPoly]
      rw [hsos (t • x), Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    have hRdeg : (Polynomial.C (x ⬝ᵥ B *ᵥ x) * Polynomial.X ^ 2).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    have hdeg : (radialPoly x (L j)).natDegree ≤ 1 :=
      SAC.natDegree_le_one_of_sum_sq_eq (fun k => radialPoly x (L k))
        (Polynomial.C (x ⬝ᵥ B *ᵥ x) * Polynomial.X ^ 2) hpoly hRdeg j
    have h1 : MvPolynomial.eval x (L j) = (radialPoly x (L j)).eval 1 := by
      rw [eval_radialPoly, one_smul]
    rw [h1]
    exact eval_one_eq_coeff_one hdeg (by rw [coeff_zero_radialPoly, hzero j])
  choose A hA using fun j : Fin m => exists_dotProduct_coeff_one_radialPoly (L j)
  have hL : ∀ x : Fin n → ℝ, ∀ j : Fin m, MvPolynomial.eval x (L j) = (A *ᵥ x) j := by
    intro x j
    rw [heval_eq_coeff1 x j, hA j x]
    rfl
  have hquad : ∀ x : Fin n → ℝ, x ⬝ᵥ B *ᵥ x = ∑ j : Fin m, ((A *ᵥ x) j) ^ 2 := by
    intro x
    simpa only [hL x] using (hsos x).symm
  obtain ⟨hBA, hrank⟩ :=
    SAC.eq_transpose_mul_self_and_rank_le_of_quadraticForm hB A hquad
  exact ⟨A, hBA, hrank, hL⟩

end SAC

#print axioms SAC.polynomial_sos_rigidity
