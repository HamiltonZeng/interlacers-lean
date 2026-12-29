module

public import SAC.SliceExtend
public import SAC.Box
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Real.Lemmas

public section

namespace SAC

open MvPolynomial

/-- Evaluating an embedded univariate polynomial `Polynomial.eval₂ C (X i) p` at `x`
equals `p.eval (x i)`. -/
private lemma eval_embed_poly {n : ℕ} (i : Fin n) (p : Polynomial ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) p) =
      p.eval (x i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval₂_add, hp, hq]
  | monomial k a =>
    simp [Polynomial.eval₂_monomial]

/-- For a nonzero multivariate polynomial `Q`, there exists a product of infinite sets `V`
on which `Q` never vanishes. -/
private lemma exists_infinite_box_ne_zero {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : Q ≠ 0) :
    ∃ V : Fin n → Set ℝ, (∀ k, (V k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ V k) → MvPolynomial.eval x Q ≠ 0 := by
  have hex : ∃ x₀ : Fin n → ℝ, MvPolynomial.eval x₀ Q ≠ 0 := by
    by_contra h
    push Not at h
    apply hQ
    exact MvPolynomial.funext_set (fun _ => Set.univ) (fun _ => Set.infinite_univ)
      (fun x _ => by simpa using h x)
  rcases hex with ⟨x₀, hx₀⟩
  have hcont : Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x Q) :=
    MvPolynomial.continuous_eval Q
  have hopen : IsOpen {x : Fin n → ℝ | MvPolynomial.eval x Q ≠ 0} :=
    isOpen_ne_fun hcont continuous_const
  have hmem : {x : Fin n → ℝ | MvPolynomial.eval x Q ≠ 0} ∈ nhds x₀ :=
    hopen.mem_nhds hx₀
  rw [nhds_pi, Filter.mem_pi'] at hmem
  rcases hmem with ⟨I, V, hV_nhds, hV_sub⟩
  refine ⟨V, ?_, ?_⟩
  · intro k
    rcases mem_nhds_iff_exists_Ioo_subset.mp (hV_nhds k) with ⟨l, u, hlu, hsub⟩
    exact (Set.Ioo_infinite (lt_trans hlu.1 hlu.2)).mono hsub
  · intro x hx
    exact hV_sub (fun k _ => hx k)

/-- Induct on a finite set of active coordinates to construct a multivariate polynomial
interpolating `f` on the box `V`, given univariate Lagrange interpolation along each axis. -/
private lemma exists_mvPolynomial_eval_eq_lagrange_piecewise {n : ℕ}
    (V : Fin n → Set ℝ) (T : Fin n → Finset ℝ) (hT : ∀ i, (T i : Set ℝ) ⊆ V i)
    (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ i : Fin n, ∀ x : Fin n → ℝ, (∀ k, x k ∈ V k) → ∀ t ∈ V i,
      f (Function.update x i t) =
        ∑ u ∈ T i, f (Function.update x i u) * (Lagrange.basis (T i) id u).eval t)
    (S : Finset (Fin n)) :
    ∀ y : Fin n → ℝ, (∀ k, y k ∈ V k) →
      ∃ R : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, (∀ k, x k ∈ V k) →
        MvPolynomial.eval x R = f (fun j => if j ∈ S then x j else y j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro y _
    refine ⟨MvPolynomial.C (f y), ?_⟩
    intro x _
    simp
  | @insert i S hi ih =>
    intro y hy
    have hsub : ∀ u : ℝ, u ∈ T i →
        ∃ R_u : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, (∀ k, x k ∈ V k) →
          MvPolynomial.eval x R_u =
            f (fun j => if j ∈ S then x j else Function.update y i u j) := by
      intro u hu
      apply ih (Function.update y i u)
      intro k
      rcases eq_or_ne k i with rfl | hki
      · simpa using hT k hu
      · simpa [Function.update_of_ne hki] using hy k
    choose R_u hR_u using hsub
    refine ⟨∑ u ∈ (T i).attach,
      R_u u.1 u.2 * Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i)
        (Lagrange.basis (T i) id u.1), ?_⟩
    intro x hx
    rw [map_sum]
    have hsum :
        ∑ u ∈ (T i).attach,
          MvPolynomial.eval x (R_u u.1 u.2 *
            Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) (Lagrange.basis (T i) id u.1)) =
        ∑ u ∈ T i,
          f (Function.update (fun j => if j ∈ S then x j else y j) i u) *
            (Lagrange.basis (T i) id u).eval (x i) := by
      rw [← Finset.sum_attach (s := T i)]
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [map_mul, hR_u u.1 u.2 x hx, eval_embed_poly]
      congr 2
      ext j
      by_cases hji : j = i
      · subst hji
        simp [hi]
      · simp [Function.update_of_ne hji]
    rw [hsum]
    set z : Fin n → ℝ := fun j => if j ∈ S then x j else y j
    have hz : ∀ k, z k ∈ V k := by
      intro k
      dsimp [z]
      split_ifs
      · exact hx k
      · exact hy k
    rw [← hf i z hz (x i) (hx i)]
    congr 1
    ext j
    by_cases hji : j = i
    · subst hji
      simp [z]
    · simp [z, hji]

/-- Arbitrary-degree generic slice divisibility: if along every coordinate `i`, for generic
other coordinates `x ∈ U`, `P(update x i t)` is divisible by `Q(update x i t)` as a
univariate polynomial in `t` with quotient of degree at most `P.totalDegree`, then `Q ∣ P`. -/
theorem generic_slice_divisibility {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ) (hQ : Q ≠ 0)
    (h : ∀ i : Fin n, ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        ∃ r : Polynomial ℝ, r.natDegree ≤ P.totalDegree ∧
          ∀ t : ℝ, MvPolynomial.eval (Function.update x i t) P =
            MvPolynomial.eval (Function.update x i t) Q * r.eval t) :
    Q ∣ P := by
  classical
  -- Step 1: Choose an infinite box V where Q does not vanish
  obtain ⟨V, hV_inf, hV_ne⟩ := exists_infinite_box_ne_zero Q hQ
  -- Step 2: For each coordinate i, fix a Finset T i ⊆ V i of cardinality P.totalDegree + 1
  have hT_exists : ∀ i : Fin n, ∃ Ti : Finset ℝ, (Ti : Set ℝ) ⊆ V i ∧ Ti.card = P.totalDegree + 1 :=
    fun i => (hV_inf i).exists_subset_card_eq (P.totalDegree + 1)
  choose T hT_sub hT_card using hT_exists
  -- Step 3 & 4: Cleared Lagrange interpolation identity for all i, x, t
  have hcleared : ∀ (i : Fin n) (t : ℝ) (x : Fin n → ℝ),
      MvPolynomial.eval (Function.update x i t) P *
        (∏ u ∈ T i, MvPolynomial.eval (Function.update x i u) Q) =
      MvPolynomial.eval (Function.update x i t) Q *
        ∑ u ∈ T i,
          MvPolynomial.eval (Function.update x i u) P *
            (∏ v ∈ (T i).erase u, MvPolynomial.eval (Function.update x i v) Q) *
            (Lagrange.basis (T i) id u).eval t := by
    intro i t
    obtain ⟨U, hU_inf, hU⟩ := h i
    let LHS : MvPolynomial (Fin n) ℝ :=
      slicePoly i t P * ∏ u ∈ T i, slicePoly i u Q
    let RHS : MvPolynomial (Fin n) ℝ :=
      slicePoly i t Q *
        ∑ u ∈ T i,
          slicePoly i u P * (∏ v ∈ (T i).erase u, slicePoly i v Q) *
            MvPolynomial.C ((Lagrange.basis (T i) id u).eval t)
    have hpoly_eq : LHS = RHS := by
      apply MvPolynomial.funext_set U hU_inf
      intro x hx
      obtain ⟨r, hr_deg, hr_eq⟩ := hU x (fun k => hx k (Set.mem_univ k))
      have hr_deg_lt : r.degree < (T i).card := by
        rw [hT_card i]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hr_deg))
      have hinterp : r = Lagrange.interpolate (T i) id (fun u => r.eval u) :=
        Lagrange.eq_interpolate Function.injective_id.injOn hr_deg_lt
      have hreval : r.eval t = ∑ u ∈ T i, r.eval u * (Lagrange.basis (T i) id u).eval t := by
        conv_lhs => rw [hinterp]
        rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum]
        simp
      simp only [LHS, RHS, map_mul, map_prod, map_sum, eval_slicePoly, MvPolynomial.eval_C]
      rw [hr_eq t, hreval, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro u hu
      rw [← Finset.mul_prod_erase (T i) (fun v => MvPolynomial.eval (Function.update x i v) Q) hu]
      rw [hr_eq u]
      ring
    intro x
    have := congrArg (MvPolynomial.eval x) hpoly_eq
    simpa only [LHS, RHS, map_mul, map_prod, map_sum, eval_slicePoly, MvPolynomial.eval_C]
      using this
  -- Step 5: Divide on the box V to get univariate Lagrange interpolation for f = P / Q
  let f : (Fin n → ℝ) → ℝ := fun y => MvPolynomial.eval y P / MvPolynomial.eval y Q
  have hf : ∀ i : Fin n, ∀ x : Fin n → ℝ, (∀ k, x k ∈ V k) → ∀ t ∈ V i,
      f (Function.update x i t) =
        ∑ u ∈ T i, f (Function.update x i u) * (Lagrange.basis (T i) id u).eval t := by
    intro i x hx t ht
    have hQt : MvPolynomial.eval (Function.update x i t) Q ≠ 0 := by
      apply hV_ne
      intro k
      by_cases hki : k = i
      · subst hki; simpa using ht
      · simpa [Function.update_of_ne hki] using hx k
    have hQu : ∀ u ∈ T i, MvPolynomial.eval (Function.update x i u) Q ≠ 0 := by
      intro u hu
      apply hV_ne
      intro k
      rcases eq_or_ne k i with rfl | hki
      · simpa using hT_sub k hu
      · simpa [Function.update_of_ne hki] using hx k
    have hProd : (∏ u ∈ T i, MvPolynomial.eval (Function.update x i u) Q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hQu
    apply mul_right_cancel₀ (mul_ne_zero hQt hProd)
    have hL : f (Function.update x i t) *
        (MvPolynomial.eval (Function.update x i t) Q *
          ∏ u ∈ T i, MvPolynomial.eval (Function.update x i u) Q) =
        MvPolynomial.eval (Function.update x i t) P *
          ∏ u ∈ T i, MvPolynomial.eval (Function.update x i u) Q := by
      dsimp [f]
      rw [← mul_assoc, div_mul_cancel₀ _ hQt]
    have hR : (∑ u ∈ T i, f (Function.update x i u) * (Lagrange.basis (T i) id u).eval t) *
        (MvPolynomial.eval (Function.update x i t) Q *
          ∏ v ∈ T i, MvPolynomial.eval (Function.update x i v) Q) =
        MvPolynomial.eval (Function.update x i t) Q *
          ∑ u ∈ T i,
            MvPolynomial.eval (Function.update x i u) P *
              (∏ v ∈ (T i).erase u, MvPolynomial.eval (Function.update x i v) Q) *
              (Lagrange.basis (T i) id u).eval t := by
      rw [mul_comm (MvPolynomial.eval (Function.update x i t) Q), ← mul_assoc,
        mul_comm _ (MvPolynomial.eval (Function.update x i t) Q)]
      rw [Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro u hu
      dsimp [f]
      rw [← Finset.mul_prod_erase (T i) (fun v => MvPolynomial.eval (Function.update x i v) Q) hu]
      have hQne := hQu u hu
      field_simp [hQne]
    rw [hL, hR]
    exact hcleared i t x
  -- Step 6: Induct over all active coordinates to find R agreeing with f on V
  have hy_exists : ∀ k : Fin n, ∃ yk : ℝ, yk ∈ V k := fun k => (hV_inf k).nonempty
  choose y hy using hy_exists
  obtain ⟨R, hR⟩ :=
    exists_mvPolynomial_eval_eq_lagrange_piecewise V T hT_sub f hf Finset.univ y hy
  -- Step 7: Conclude Q ∣ P via funext_set on V
  refine ⟨R, ?_⟩
  apply MvPolynomial.funext_set V hV_inf
  intro x hx
  have hx' : ∀ k, x k ∈ V k := fun k => hx k (Set.mem_univ k)
  have hRx : MvPolynomial.eval x R = f x := by
    simpa using hR x hx'
  rw [map_mul, hRx]
  dsimp [f]
  exact (mul_div_cancel₀ _ (hV_ne x hx')).symm

#print axioms generic_slice_divisibility

end SAC
