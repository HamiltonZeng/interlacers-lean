module

public import SAC.UnivarSOS
public import SAC.ChartData

public section

namespace SAC

open Polynomial

theorem extra_variable_elim {n m : ℕ}
    (g : Fin m → Polynomial (MvPolynomial (Fin n) ℝ))
    (D : (Fin n → ℝ) → ℝ)
    (hsos : ∀ (t : ℝ) (z : Fin n → ℝ),
      (∑ j, ((Polynomial.map (MvPolynomial.eval z) (g j)).eval t) ^ 2) = D z) :
    ∃ f : Fin m → MvPolynomial (Fin n) ℝ,
      (∀ z, (∑ j, (MvPolynomial.eval z (f j)) ^ 2) = D z) ∧
      ∀ (t : ℝ) (z : Fin n → ℝ) j,
        (Polynomial.map (MvPolynomial.eval z) (g j)).eval t = MvPolynomial.eval z (f j) := by
  have hconst : ∀ (t : ℝ) (z : Fin n → ℝ) j,
      (Polynomial.map (MvPolynomial.eval z) (g j)).eval t = MvPolynomial.eval z ((g j).coeff 0) := by
    intro t z j
    let p : Fin m → Polynomial ℝ := fun i => Polynomial.map (MvPolynomial.eval z) (g i)
    have hpoly : (∑ i : Fin m, (p i) ^ 2) = Polynomial.C (D z) := by
      apply Polynomial.funext
      intro s
      have hev : (Polynomial.evalRingHom s) (∑ i : Fin m, (p i) ^ 2) =
          ∑ i : Fin m, ((p i).eval s) ^ 2 := by
        simp only [map_sum, map_pow, Polynomial.coe_evalRingHom]
      rw [Polynomial.coe_evalRingHom] at hev
      rw [hev, Polynomial.eval_C]
      exact hsos s z
    have hdeg : ∀ i : Fin m, (p i).natDegree ≤ 1 :=
      natDegree_le_one_of_sum_sq_eq p (Polynomial.C (D z)) hpoly (by simp)
    have hsum1 : ∑ i : Fin m, ((p i).coeff 1) ^ 2 = 0 := by
      have hc2 := congrArg (fun q : Polynomial ℝ => q.coeff 2) hpoly
      rw [coeff_finset_sum, Polynomial.coeff_C] at hc2
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hc2
      rw [← hc2]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (coeff_sq_two_mul_of_natDegree_le (p i) 1 (hdeg i)).symm
    have hcoeff1 : (p j).coeff 1 = 0 :=
      eq_zero_of_sum_sq_eq_zero Finset.univ (fun i => (p i).coeff 1) hsum1 j (Finset.mem_univ j)
    have hdeg0 : (p j).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_le_pred_of_coeff_eq_zero (p j) 1 (hdeg j) Nat.one_pos hcoeff1)
    have hp_const : p j = Polynomial.C ((p j).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    change (p j).eval t = MvPolynomial.eval z ((g j).coeff 0)
    rw [hp_const, Polynomial.eval_C]
    exact Polynomial.coeff_map (MvPolynomial.eval z) 0
  refine ⟨fun j => (g j).coeff 0, ?_, hconst⟩
  intro z
  simpa [hconst 0 z] using hsos 0 z

#print axioms extra_variable_elim

end SAC
