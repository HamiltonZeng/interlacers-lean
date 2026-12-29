module

public import SAC.Poles
public import SAC.UnivarSOS
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Funext

public section

namespace SAC

open Polynomial

private noncomputable def slicePoly {n : ℕ} (i : Fin n) (x : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun j => if j = i then Polynomial.X else Polynomial.C (x j)) P

private lemma eval_slicePoly {n : ℕ} (i : Fin n) (x : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    (slicePoly i x P).eval t = MvPolynomial.eval (Function.update x i t) P := by
  unfold slicePoly
  change (Polynomial.evalRingHom t)
      (MvPolynomial.eval₂ Polynomial.C
        (fun j => if j = i then Polynomial.X else Polynomial.C (x j)) P) =
    MvPolynomial.eval (Function.update x i t) P
  rw [MvPolynomial.hom_eval₂]
  have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext r
    simp
  have hf :
      (fun j => (Polynomial.evalRingHom t)
          (if j = i then Polynomial.X else Polynomial.C (x j))) =
        Function.update x i t := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, Function.update_of_ne]
  rw [hC, hf]
  rfl

private lemma natDegree_slicePoly_le {n : ℕ} (i : Fin n) (x : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    (slicePoly i x P).natDegree ≤ P.totalDegree := by
  unfold slicePoly
  rw [MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  calc
    (Polynomial.C (P.coeff d) *
        ∏ j : Fin n, (if j = i then Polynomial.X else Polynomial.C (x j)) ^ d j).natDegree
      ≤ (∏ j : Fin n, (if j = i then Polynomial.X else Polynomial.C (x j)) ^ d j).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ j : Fin n,
        ((if j = i then Polynomial.X else Polynomial.C (x j)) ^ d j).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ j : Fin n, (if j = i then d j else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i
        · simp [hj]
        · simp [hj]
    _ = d i := by simp
    _ ≤ d.sum (fun _ e => e) := by
        by_cases hdi : d i = 0
        · simp [hdi]
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hdi)
    _ ≤ P.totalDegree := Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hd

theorem dvd_of_splits_of_abs_eval_le (p q : Polynomial ℝ) (hq : q ≠ 0) (hqs : q.Splits)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hb : ∀ t : ℝ, |p.eval t| ≤ g t * |q.eval t|) :
    q ∣ p := by
  have hmain : ∀ d : ℕ, ∀ p q : Polynomial ℝ,
      q.natDegree = d → q ≠ 0 → q.Splits →
      (∀ t : ℝ, |p.eval t| ≤ g t * |q.eval t|) → q ∣ p := by
    intro d
    induction d with
    | zero =>
      intro p q hdeg hq _ _
      set c : ℝ := q.coeff 0
      have hqC : q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have hc0 : c ≠ 0 := by
        intro h0
        apply hq
        rw [hqC, h0, map_zero]
      refine ⟨Polynomial.C c⁻¹ * p, ?_⟩
      rw [hqC, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
    | succ d ih =>
      intro p q hdeg hq hqs hb
      have hcard : q.roots.card = d + 1 := by
        rw [← hqs.natDegree_eq_card_roots, hdeg]
      have hroots_ne : q.roots ≠ 0 := by
        intro h0
        rw [h0, Multiset.card_zero] at hcard
        omega
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
      have hroot : q.IsRoot a := (Polynomial.mem_roots hq).mp ha
      have hqa : q.eval a = 0 := hroot
      have hpa : p.eval a = 0 := by
        have hle := hb a
        rw [hqa, abs_zero, mul_zero] at hle
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      obtain ⟨p₁, hp₁⟩ := Polynomial.dvd_iff_isRoot.mpr hpa
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hq₁ne : q₁ ≠ 0 := by
        intro h0
        apply hq
        rw [hq₁, h0, mul_zero]
      have hXne : (Polynomial.X - Polynomial.C a : Polynomial ℝ) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero a
      have hq₁deg : q₁.natDegree = d := by
        have hmul : q.natDegree = (Polynomial.X - Polynomial.C a).natDegree + q₁.natDegree := by
          rw [hq₁, Polynomial.natDegree_mul hXne hq₁ne]
        rw [hdeg, Polynomial.natDegree_X_sub_C] at hmul
        omega
      have hq₁s : q₁.Splits := hqs.of_dvd hq ⟨Polynomial.X - Polynomial.C a, by rw [hq₁, mul_comm]⟩
      have hb₁_ne : ∀ t ∈ {t : ℝ | (Polynomial.X - Polynomial.C a).eval t ≠ 0},
          |p₁.eval t| ≤ g t * |q₁.eval t| := by
        intro t ht
        simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at ht
        have hta : 0 < |t - a| := abs_pos.mpr ht
        have hle := hb t
        rw [hp₁, hq₁] at hle
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          abs_mul] at hle
        rw [mul_left_comm] at hle
        exact le_of_mul_le_mul_left hle hta
      have hb₁ : ∀ t : ℝ, |p₁.eval t| ≤ g t * |q₁.eval t| :=
        SAC.abs_eval_le_of_dense hg (SAC.dense_eval_ne_zero hXne) hb₁_ne
      obtain ⟨r, hr⟩ := ih p₁ q₁ hq₁deg hq₁ne hq₁s hb₁
      refine ⟨r, ?_⟩
      rw [hp₁, hq₁, hr, mul_assoc]
  exact hmain q.natDegree p q rfl hq hqs hb

theorem bounded_slice_quotient {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (x : Fin n → ℝ) (q : Polynomial ℝ) (hq : q ≠ 0) (hqs : q.Splits)
    (heq : ∀ t : ℝ, q.eval t = MvPolynomial.eval (Function.update x i t) Q)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hb : ∀ t : ℝ, |MvPolynomial.eval (Function.update x i t) P| ≤
      g t * |MvPolynomial.eval (Function.update x i t) Q|) :
    ∃ r : Polynomial ℝ, r.natDegree ≤ P.totalDegree ∧
      ∀ t : ℝ, MvPolynomial.eval (Function.update x i t) P =
        MvPolynomial.eval (Function.update x i t) Q * r.eval t := by
  let p : Polynomial ℝ := slicePoly i x P
  have hp_eval : ∀ t : ℝ, p.eval t = MvPolynomial.eval (Function.update x i t) P :=
    eval_slicePoly i x P
  have hbp : ∀ t : ℝ, |p.eval t| ≤ g t * |q.eval t| := by
    intro t
    rw [hp_eval t, heq t]
    exact hb t
  obtain ⟨r, hr⟩ := dvd_of_splits_of_abs_eval_le p q hq hqs g hg hbp
  refine ⟨r, ?_, ?_⟩
  · by_cases hr0 : r = 0
    · simp [hr0]
    · have hdeg : p.natDegree = q.natDegree + r.natDegree := by
        rw [hr, Polynomial.natDegree_mul hq hr0]
      have hle : r.natDegree ≤ p.natDegree := by omega
      exact hle.trans (natDegree_slicePoly_le i x P)
  · intro t
    rw [← hp_eval t, ← heq t, hr, Polynomial.eval_mul]

#print axioms SAC.dvd_of_splits_of_abs_eval_le
#print axioms SAC.bounded_slice_quotient

end SAC

end
