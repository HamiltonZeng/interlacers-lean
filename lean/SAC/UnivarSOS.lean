module

public import SAC.Poles
public import Mathlib.Tactic.Ring

public section

namespace SAC

open Polynomial BigOperators

/-- If a finite sum of squares of real numbers vanishes, each summand vanishes. -/
lemma eq_zero_of_sum_sq_eq_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∑ i ∈ s, (f i) ^ 2 = 0) : ∀ i ∈ s, f i = 0 := by
  have hsq : ∀ i ∈ s, (f i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp h
  intro i hi
  exact sq_eq_zero_iff.mp (hsq i hi)

/-- If `(X - C a)` divides a sum of squares of real polynomials, it divides each summand. -/
lemma X_sub_C_dvd_of_dvd_sum_sq {n : ℕ} (a : ℝ) (G : Fin n → Polynomial ℝ)
    (h : (X - C a) ∣ ∑ j, (G j) ^ 2) : ∀ j, (X - C a) ∣ G j := by
  rcases h with ⟨P, hP⟩
  have heval : ∑ j, ((G j).eval a) ^ 2 = 0 := by
    have h1 := congrArg (Polynomial.evalRingHom a) hP
    simp only [map_sum, map_pow, map_mul, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at h1
    exact h1
  intro j
  have hj : (G j).eval a = 0 :=
    eq_zero_of_sum_sq_eq_zero Finset.univ (fun i => (G i).eval a) heval j (Finset.mem_univ j)
  exact Polynomial.dvd_iff_isRoot.mpr hj

/-- Canceling a single linear factor `(X - C a)` from a sum-of-squares identity. -/
lemma cancel_linear_factor_sos {n : ℕ} (a : ℝ) (Q₁ R : Polynomial ℝ) (G : Fin n → Polynomial ℝ)
    (hEq : (∑ j, (G j) ^ 2) = ((X - C a) * Q₁) ^ 2 * R) :
    ∃ G' : Fin n → Polynomial ℝ,
      (∀ j, G j = (X - C a) * G' j) ∧ (∑ j, (G' j) ^ 2) = Q₁ ^ 2 * R := by
  have hdiv : (X - C a) ∣ ∑ j, (G j) ^ 2 := by
    refine ⟨(X - C a) * Q₁ ^ 2 * R, ?_⟩
    rw [hEq]
    ring
  have hdvd : ∀ j, (X - C a) ∣ G j := X_sub_C_dvd_of_dvd_sum_sq a G hdiv
  choose G' hG' using hdvd
  refine ⟨G', hG', ?_⟩
  have hfac : (X - C a) ^ 2 * (∑ j, (G' j) ^ 2) = (X - C a) ^ 2 * (Q₁ ^ 2 * R) := by
    calc
      (X - C a) ^ 2 * (∑ j, (G' j) ^ 2)
          = ∑ j, (X - C a) ^ 2 * (G' j) ^ 2 := by rw [Finset.mul_sum]
      _ = ∑ j, ((X - C a) * G' j) ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
      _ = ∑ j, (G j) ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← hG' j]
      _ = ((X - C a) * Q₁) ^ 2 * R := hEq
      _ = (X - C a) ^ 2 * (Q₁ ^ 2 * R) := by ring
  exact mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero a)) hfac

/-- Base case: canceling a nonzero constant polynomial from a sum-of-squares identity. -/
lemma cancel_const_sos {n : ℕ} (Q R : Polynomial ℝ) (G : Fin n → Polynomial ℝ)
    (hQ : Q ≠ 0) (hdeg : Q.natDegree = 0)
    (hEq : (∑ j, (G j) ^ 2) = Q ^ 2 * R) :
    ∃ L : Fin n → Polynomial ℝ, (∀ j, G j = Q * L j) ∧ (∑ j, (L j) ^ 2) = R := by
  set c : ℝ := Q.coeff 0
  have hQC : Q = C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 : c ≠ 0 := by
    intro h0
    apply hQ
    rw [hQC, h0, map_zero]
  refine ⟨fun j => C c⁻¹ * G j, ?_, ?_⟩
  · intro j
    rw [hQC, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have hfac : Q ^ 2 * (∑ j, (C c⁻¹ * G j) ^ 2) = Q ^ 2 * R := by
      calc
        Q ^ 2 * (∑ j, (C c⁻¹ * G j) ^ 2)
            = ∑ j, Q ^ 2 * (C c⁻¹ * G j) ^ 2 := by rw [Finset.mul_sum]
        _ = ∑ j, (Q * (C c⁻¹ * G j)) ^ 2 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
        _ = ∑ j, (G j) ^ 2 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hQC, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
        _ = Q ^ 2 * R := hEq
    exact mul_left_cancel₀ (pow_ne_zero 2 hQ) hfac

/-- If `Q ≠ 0` splits over `ℝ` and `∑ j, (G j)^2 = Q^2 * R`, then `Q` divides each `G j`
and the quotients satisfy `∑ j, (L j)^2 = R`. -/
lemma sos_cancel_splits {n : ℕ} (R : Polynomial ℝ) :
    ∀ d : ℕ, ∀ (Q : Polynomial ℝ) (G : Fin n → Polynomial ℝ),
      Q.natDegree = d → Q ≠ 0 → Q.Splits → (∑ j, (G j) ^ 2) = Q ^ 2 * R →
      ∃ L : Fin n → Polynomial ℝ, (∀ j, G j = Q * L j) ∧ (∑ j, (L j) ^ 2) = R := by
  intro d
  induction d with
  | zero =>
    intro Q G hdeg hQ _ hEq
    exact cancel_const_sos Q R G hQ hdeg hEq
  | succ d ih =>
    intro Q G hdeg hQ hSplits hEq
    have hcard : Q.roots.card = d + 1 := by
      rw [← hSplits.natDegree_eq_card_roots, hdeg]
    have hroots_ne : Q.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hroot : Q.IsRoot a := (Polynomial.mem_roots hQ).mp ha
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ₁
      exact hQ hQ₁
    have hQ₁_splits : Q₁.Splits := by
      refine hSplits.of_dvd hQ ?_
      exact ⟨X - C a, by rw [mul_comm, hQ₁]⟩
    have hQ₁_deg : Q₁.natDegree = d := by
      have hmul : Q.natDegree = (X - C a).natDegree + Q₁.natDegree := by
        rw [hQ₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ₁_ne]
      rw [hdeg, Polynomial.natDegree_X_sub_C] at hmul
      omega
    have hEq' : (∑ j, (G j) ^ 2) = ((X - C a) * Q₁) ^ 2 * R := by
      rw [← hQ₁, hEq]
    obtain ⟨G', hG', hEq₁⟩ := cancel_linear_factor_sos a Q₁ R G hEq'
    obtain ⟨L, hL, hSumL⟩ := ih Q₁ G' hQ₁_deg hQ₁_ne hQ₁_splits hEq₁
    refine ⟨L, ?_, hSumL⟩
    intro j
    rw [hG' j, hL j, ← mul_assoc, ← hQ₁]

/-- For a polynomial `p` of degree at most `d`, the degree-`2 * d` coefficient of `p ^ 2`
is `(p.coeff d) ^ 2`. -/
lemma coeff_sq_two_mul_of_natDegree_le (p : Polynomial ℝ) (d : ℕ) (hp : p.natDegree ≤ d) :
    (p ^ 2).coeff (2 * d) = (p.coeff d) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d, d)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : d < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : d < x.2 := by
        by_contra h2
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h2), mul_zero]
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.mem_antidiagonal]
    omega

/-- If `p.natDegree ≤ d`, `0 < d`, and `p.coeff d = 0`, then `p.natDegree ≤ d - 1`. -/
lemma natDegree_le_pred_of_coeff_eq_zero (p : Polynomial ℝ) (d : ℕ)
    (hp : p.natDegree ≤ d) (hd : 0 < d) (hcoeff : p.coeff d = 0) :
    p.natDegree ≤ d - 1 := by
  have hne : p.natDegree ≠ d := by
    intro heq
    have hlc : p.leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, heq, hcoeff]
    have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
    rw [hp0, Polynomial.natDegree_zero] at heq
    omega
  omega

/-- Coefficient of a finite sum of polynomials is the sum of the coefficients. -/
lemma coeff_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- If a sum of squares of real polynomials equals `R` with `R.natDegree ≤ 2`,
then every summand has degree at most `1`. -/
lemma natDegree_le_one_of_sum_sq_eq {n : ℕ} (L : Fin n → Polynomial ℝ) (R : Polynomial ℝ)
    (hSum : (∑ j, (L j) ^ 2) = R) (hR : R.natDegree ≤ 2) :
    ∀ j, (L j).natDegree ≤ 1 := by
  set d : ℕ := Finset.univ.sup (fun j : Fin n => (L j).natDegree) with hd_def
  have hle_d : ∀ j : Fin n, (L j).natDegree ≤ d := fun j =>
    Finset.le_sup (f := fun j : Fin n => (L j).natDegree) (Finset.mem_univ j)
  by_cases hd : d ≤ 1
  · intro j
    exact le_trans (hle_d j) hd
  · exfalso
    have hd_gt : 1 < d := by omega
    have hRcoeff : R.coeff (2 * d) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hsum_coeff : ∑ j : Fin n, ((L j).coeff d) ^ 2 = 0 := by
      calc
        ∑ j : Fin n, ((L j).coeff d) ^ 2
            = ∑ j : Fin n, ((L j) ^ 2).coeff (2 * d) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              exact (coeff_sq_two_mul_of_natDegree_le (L j) d (hle_d j)).symm
        _ = (∑ j : Fin n, (L j) ^ 2).coeff (2 * d) := by
              rw [coeff_finset_sum]
        _ = R.coeff (2 * d) := by rw [hSum]
        _ = 0 := hRcoeff
    have hcoeff_zero : ∀ j : Fin n, (L j).coeff d = 0 := fun j =>
      eq_zero_of_sum_sq_eq_zero Finset.univ (fun i => (L i).coeff d) hsum_coeff j (Finset.mem_univ j)
    have hle_pred : ∀ j : Fin n, (L j).natDegree ≤ d - 1 := fun j =>
      natDegree_le_pred_of_coeff_eq_zero (L j) d (hle_d j) (by omega) (hcoeff_zero j)
    have hd_le_pred : d ≤ d - 1 := by
      rw [hd_def]
      exact Finset.sup_le (fun j _ => hle_pred j)
    omega

/-- Univariate split sum-of-squares cancellation with degree bound. -/
theorem univar_sos_cancel {n : ℕ} (G : Fin n → Polynomial ℝ) (Q R : Polynomial ℝ)
    (hQ : Q ≠ 0) (hSplits : Q.Splits)
    (hEq : (∑ j, (G j) ^ 2) = Q ^ 2 * R)
    (hR : R.natDegree ≤ 2) :
    ∃ L : Fin n → Polynomial ℝ, (∀ j, G j = Q * L j) ∧ (∀ j, (L j).natDegree ≤ 1) := by
  obtain ⟨L, hGL, hSumL⟩ := sos_cancel_splits R Q.natDegree Q G rfl hQ hSplits hEq
  exact ⟨L, hGL, natDegree_le_one_of_sum_sq_eq L R hSumL hR⟩

#print axioms univar_sos_cancel

end SAC
