module

public import SAC.Interpolation
public import SAC.GeneralSlice
public import Mathlib.Topology.Algebra.MvPolynomial

public section

namespace SAC

/-- Multivariate pole removal: if `|P(x)| ≤ g(x) |Q(x)|` on a dense set for a continuous
function `g`, and `Q` splits along generic coordinate lines in each direction, then `Q ∣ P`. -/
theorem multivariate_pole_removal {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hQ : Q ≠ 0)
    (hsplit : ∀ i : Fin n, ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        ∃ q : Polynomial ℝ, q ≠ 0 ∧ q.Splits ∧
          ∀ t : ℝ, q.eval t = MvPolynomial.eval (Function.update x i t) Q)
    (g : (Fin n → ℝ) → ℝ) (hg : Continuous g)
    {s : Set (Fin n → ℝ)} (hs : Dense s)
    (hb : ∀ x ∈ s, |MvPolynomial.eval x P| ≤ g x * |MvPolynomial.eval x Q|) :
    Q ∣ P := by
  have hall : ∀ x : Fin n → ℝ, |MvPolynomial.eval x P| ≤ g x * |MvPolynomial.eval x Q| := by
    have hclosed : IsClosed {x : Fin n → ℝ |
        |MvPolynomial.eval x P| ≤ g x * |MvPolynomial.eval x Q|} := by
      refine isClosed_le ?_ ?_
      · exact (MvPolynomial.continuous_eval P).abs
      · exact hg.mul (MvPolynomial.continuous_eval Q).abs
    have hsub : closure s ⊆ {x : Fin n → ℝ |
        |MvPolynomial.eval x P| ≤ g x * |MvPolynomial.eval x Q|} :=
      closure_minimal hb hclosed
    rw [hs.closure_eq] at hsub
    intro x
    exact hsub (Set.mem_univ x)
  apply generic_slice_divisibility P Q hQ
  intro i
  obtain ⟨U, hUinf, hUq⟩ := hsplit i
  refine ⟨U, hUinf, ?_⟩
  intro x hx
  obtain ⟨q, hq0, hqsplit, hqeval⟩ := hUq x hx
  have hcont_upd : Continuous (fun t : ℝ => g (Function.update x i t)) := by
    refine hg.comp (continuous_pi fun k => ?_)
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self]
      exact continuous_id
    · simp only [Function.update_of_ne hki]
      exact continuous_const
  exact bounded_slice_quotient P Q i x q hq0 hqsplit hqeval
    (fun t => g (Function.update x i t)) hcont_upd
    (fun t => hall (Function.update x i t))

/-- Corollary for `Q` whose coordinate slices factor as a nonzero scalar times a power of the
slice coordinate and a splitting univariate polynomial witness. -/
theorem multivariate_pole_removal_slice_power_mul {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hQ : Q ≠ 0)
    (hslice : ∀ i : Fin n, ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        ∃ (c : ℝ) (d : ℕ) (q : Polynomial ℝ), c ≠ 0 ∧ q ≠ 0 ∧ q.Splits ∧
          ∀ t : ℝ, MvPolynomial.eval (Function.update x i t) Q =
            c * t ^ d * q.eval t)
    (g : (Fin n → ℝ) → ℝ) (hg : Continuous g)
    {s : Set (Fin n → ℝ)} (hs : Dense s)
    (hb : ∀ x ∈ s, |MvPolynomial.eval x P| ≤ g x * |MvPolynomial.eval x Q|) :
    Q ∣ P := by
  refine multivariate_pole_removal P Q hQ ?_ g hg hs hb
  intro i
  obtain ⟨U, hUinf, hU⟩ := hslice i
  refine ⟨U, hUinf, ?_⟩
  intro x hx
  obtain ⟨c, d, q, hc0, hq0, hqsplit, hqeval⟩ := hU x hx
  refine ⟨Polynomial.C c * Polynomial.X ^ d * q, ?_, ?_, ?_⟩
  · exact mul_ne_zero
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) (pow_ne_zero d Polynomial.X_ne_zero))
      hq0
  · exact ((Polynomial.Splits.C c).mul (Polynomial.Splits.X_pow d)).mul hqsplit
  · intro t
    rw [hqeval t]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]

/-- Corollary for `Q = (∏ k, X k ^ e k) * H`, where `H` has splitting slice witnesses along each
coordinate (for instance, a polynomial pencil in the coordinates). -/
theorem multivariate_pole_removal_monomial_mul {n : ℕ}
    (P H : MvPolynomial (Fin n) ℝ) (e : Fin n → ℕ) (hH : H ≠ 0)
    (hsplit : ∀ i : Fin n, ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        ∃ q : Polynomial ℝ, q ≠ 0 ∧ q.Splits ∧
          ∀ t : ℝ, q.eval t = MvPolynomial.eval (Function.update x i t) H)
    (g : (Fin n → ℝ) → ℝ) (hg : Continuous g)
    {s : Set (Fin n → ℝ)} (hs : Dense s)
    (hb : ∀ x ∈ s, |MvPolynomial.eval x P| ≤
      g x * |MvPolynomial.eval x ((∏ k : Fin n, MvPolynomial.X k ^ e k) * H)|) :
    ((∏ k : Fin n, MvPolynomial.X k ^ e k) * H) ∣ P := by
  have hM0 : (∏ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) ℝ) ^ e k) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    exact pow_ne_zero (e k) (MvPolynomial.X_ne_zero k)
  have hQ0 : ((∏ k : Fin n, MvPolynomial.X k ^ e k) * H) ≠ 0 := mul_ne_zero hM0 hH
  refine multivariate_pole_removal_slice_power_mul P
    ((∏ k : Fin n, MvPolynomial.X k ^ e k) * H) hQ0 ?_ g hg hs hb
  intro i
  obtain ⟨U, hUinf, hUH⟩ := hsplit i
  refine ⟨fun k => U k \ {0}, fun k => (hUinf k).sdiff (Set.finite_singleton 0), ?_⟩
  intro x hx
  obtain ⟨q, hq0, hqsplit, hqeval⟩ := hUH x (fun k => (hx k).1)
  refine ⟨∏ k ∈ Finset.univ.erase i, (x k) ^ e k, e i, q, ?_, hq0, hqsplit, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    exact pow_ne_zero (e k) (by simpa [Set.mem_sdiff, Set.mem_singleton_iff] using (hx k).2)
  · intro t
    rw [map_mul, map_prod, ← hqeval t]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k => MvPolynomial.eval (Function.update x i t) (MvPolynomial.X k ^ e k))
      (Finset.mem_univ i)]
    have hrest :
        ∏ k ∈ Finset.univ.erase i,
          MvPolynomial.eval (Function.update x i t) (MvPolynomial.X k ^ e k) =
        ∏ k ∈ Finset.univ.erase i, (x k) ^ e k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [Function.update_of_ne hki]
    rw [hrest]
    simp [mul_comm, mul_left_comm]

/-- A nonzero multivariate polynomial whose degree in each coordinate is at most `1` (such as an
affine-linear or multilinear pencil) admits splitting slice witnesses along every coordinate. -/
private lemma exists_split_witness_of_degreeOf_le_one {n : ℕ}
    (H : MvPolynomial (Fin n) ℝ) (hH : H ≠ 0) (hdeg : ∀ i : Fin n, H.degreeOf i ≤ 1) :
    ∀ i : Fin n, ∃ U : Fin n → Set ℝ, (∀ k, (U k).Infinite) ∧
      ∀ x : Fin n → ℝ, (∀ k, x k ∈ U k) →
        ∃ q : Polynomial ℝ, q ≠ 0 ∧ q.Splits ∧
          ∀ t : ℝ, q.eval t = MvPolynomial.eval (Function.update x i t) H := by
  have hex : ∃ x₀ : Fin n → ℝ, MvPolynomial.eval x₀ H ≠ 0 := by
    by_contra h
    push Not at h
    apply hH
    exact MvPolynomial.funext_set (fun _ => Set.univ) (fun _ => Set.infinite_univ)
      (fun x _ => by simpa using h x)
  obtain ⟨x₀, hx₀⟩ := hex
  have hopen : IsOpen {x : Fin n → ℝ | MvPolynomial.eval x H ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval H) continuous_const
  have hmem : {x : Fin n → ℝ | MvPolynomial.eval x H ≠ 0} ∈ nhds x₀ :=
    hopen.mem_nhds hx₀
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨_, V, hV_nhds, hV_sub⟩ := hmem
  have hV_inf : ∀ k : Fin n, (V k).Infinite := by
    intro k
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV_nhds k)
    exact (Set.Ioo_infinite (lt_trans hlu.1 hlu.2)).mono hsub
  intro i
  refine ⟨V, hV_inf, ?_⟩
  intro x hx
  let q : Polynomial ℝ :=
    MvPolynomial.eval₂ Polynomial.C
      (fun j => if j = i then Polynomial.X else Polynomial.C (x j)) H
  have hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (Function.update x i t) H := by
    intro t
    change (Polynomial.evalRingHom t)
        (MvPolynomial.eval₂ Polynomial.C
          (fun j => if j = i then Polynomial.X else Polynomial.C (x j)) H) =
      MvPolynomial.eval (Function.update x i t) H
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
  have hq0 : q ≠ 0 := by
    intro h0
    have hval := hq_eval (x i)
    rw [h0, Polynomial.eval_zero, Function.update_eq_self] at hval
    exact hV_sub (fun k _ => hx k) hval.symm
  have hq_deg : q.natDegree ≤ 1 := by
    have hle : q.natDegree ≤ H.degreeOf i := by
      unfold q
      rw [MvPolynomial.eval₂_eq']
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
      calc
        (Polynomial.C (H.coeff d) *
            ∏ j : Fin n, (if j = i then Polynomial.X else Polynomial.C (x j)) ^ d j).natDegree
          ≤ (∏ j : Fin n,
              (if j = i then Polynomial.X else Polynomial.C (x j)) ^ d j).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ ≤ ∑ j : Fin n,
            ((if j = i then Polynomial.X else Polynomial.C (x j)) ^ d j).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ j : Fin n, (if j = i then d j else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj : j = i <;> simp [hj]
        _ = d i := by simp
        _ ≤ H.degreeOf i := MvPolynomial.le_degreeOf_of_mem_support i hd
    exact hle.trans (hdeg i)
  refine ⟨q, hq0, Polynomial.Splits.of_natDegree_le_one hq_deg, hq_eval⟩

/-- Corollary for `Q = (∏ k, X k ^ e k) * H`, where `H` is a nonzero multiaffine/linear pencil
(`∀ i, H.degreeOf i ≤ 1`). -/
theorem multivariate_pole_removal_monomial_mul_pencil {n : ℕ}
    (P H : MvPolynomial (Fin n) ℝ) (e : Fin n → ℕ)
    (hH : H ≠ 0) (hdeg : ∀ i : Fin n, H.degreeOf i ≤ 1)
    (g : (Fin n → ℝ) → ℝ) (hg : Continuous g)
    {s : Set (Fin n → ℝ)} (hs : Dense s)
    (hb : ∀ x ∈ s, |MvPolynomial.eval x P| ≤
      g x * |MvPolynomial.eval x ((∏ k : Fin n, MvPolynomial.X k ^ e k) * H)|) :
    ((∏ k : Fin n, MvPolynomial.X k ^ e k) * H) ∣ P :=
  multivariate_pole_removal_monomial_mul P H e hH
    (exists_split_witness_of_degreeOf_le_one H hH hdeg) g hg hs hb

#print axioms multivariate_pole_removal
#print axioms multivariate_pole_removal_slice_power_mul
#print axioms multivariate_pole_removal_monomial_mul
#print axioms multivariate_pole_removal_monomial_mul_pencil

end SAC
