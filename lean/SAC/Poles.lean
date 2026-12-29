module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas

public section

namespace SAC

open Polynomial

/-- The complement of the zero set of a nonzero real polynomial is dense in `ℝ`. -/
theorem dense_eval_ne_zero {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    Dense {t : ℝ | Q.eval t ≠ 0} := by
  classical
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let T : Finset ℝ := Q.roots.toFinset.filter (fun r => x < r)
  have hmem : ∀ y : ℝ, x < y → y < x + ε → (∀ r ∈ T, y < r) →
      y ∈ U ∩ {t : ℝ | Q.eval t ≠ 0} := by
    intro y hxy hyε hlt
    refine ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
      exact sub_lt_iff_lt_add'.mpr hyε
    · intro hy0
      have hyT : y ∈ T := by
        simp only [T, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
        exact ⟨hy0, hxy⟩
      exact lt_irrefl y (hlt y hyT)
  by_cases hT : T.Nonempty
  · let m := T.min' hT
    have hxm : x < m := (Finset.mem_filter.mp (T.min'_mem hT)).2
    let δ := min ε (m - x)
    have hδ : 0 < δ := lt_min hε (sub_pos.mpr hxm)
    refine ⟨x + δ / 2, hmem (x + δ / 2)
      (lt_add_of_pos_right x (half_pos hδ))
      (add_lt_add_of_le_of_lt (le_refl x)
        (lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _))) ?_⟩
    intro r hr
    calc x + δ / 2 < x + δ := add_lt_add_of_le_of_lt (le_refl x) (half_lt_self hδ)
      _ ≤ x + (m - x) := add_le_add (le_refl x) (min_le_right _ _)
      _ = m := add_sub_cancel x m
      _ ≤ r := T.min'_le r hr
  · refine ⟨x + ε / 2, hmem (x + ε / 2)
      (lt_add_of_pos_right x (half_pos hε))
      (add_lt_add_of_le_of_lt (le_refl x) (half_lt_self hε)) ?_⟩
    intro r hr
    exact absurd ⟨r, hr⟩ hT

/-- If `|P(t)| ≤ g(t) |Q(t)|` holds on a dense subset of `ℝ` for continuous `g`,
then it holds for all `t : ℝ`. -/
theorem abs_eval_le_of_dense {P Q : Polynomial ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    {s : Set ℝ} (hs : Dense s) (hbound : ∀ t ∈ s, |P.eval t| ≤ g t * |Q.eval t|) :
    ∀ t : ℝ, |P.eval t| ≤ g t * |Q.eval t| := by
  have hclosed : IsClosed {t : ℝ | |P.eval t| ≤ g t * |Q.eval t|} :=
    isClosed_le (continuous_abs.comp P.continuous) (hg.mul (continuous_abs.comp Q.continuous))
  have hsub : closure s ⊆ {t : ℝ | |P.eval t| ≤ g t * |Q.eval t|} :=
    hclosed.closure_subset_iff.mpr hbound
  intro t
  exact hsub (by rw [hs.closure_eq]; trivial)

/-- Univariate pole-cancellation lemma (bound everywhere): if `Q` splits over `ℝ`,
`P` and `Q` are coprime, and `|P(t)| ≤ g(t) |Q(t)|` for all `t : ℝ`, then `Q.degree = 0`. -/
theorem degree_eq_zero_of_abs_eval_le_forall {P Q : Polynomial ℝ} {g : ℝ → ℝ}
    (hsplit : Q.Splits) (hcop : IsCoprime P Q)
    (hbound : ∀ t : ℝ, |P.eval t| ≤ g t * |Q.eval t|) :
    Q.degree = 0 := by
  by_contra hdeg
  obtain ⟨r, hr⟩ := hsplit.exists_eval_eq_zero hdeg
  have hPr_le : |P.eval r| ≤ 0 := by
    simpa [hr] using hbound r
  have hPr : P.eval r = 0 := abs_eq_zero.mp (le_antisymm hPr_le (abs_nonneg _))
  obtain ⟨a, b, hab⟩ := hcop
  have h1 := congr_arg (Polynomial.eval r) hab
  simp [hr, hPr] at h1

/-- Univariate part of Lemma 2.3: if `Q ≠ 0`, `Q` splits over `ℝ`, `P` and `Q` are coprime,
`g : ℝ → ℝ` is continuous, and `|P(t)| ≤ g(t) |Q(t)|` whenever `Q(t) ≠ 0`, then `Q.degree = 0`. -/
theorem degree_eq_zero_of_abs_eval_le {P Q : Polynomial ℝ} {g : ℝ → ℝ}
    (hQ : Q ≠ 0) (hsplit : Q.Splits) (hcop : IsCoprime P Q) (hg : Continuous g)
    (hbound : ∀ t : ℝ, Q.eval t ≠ 0 → |P.eval t| ≤ g t * |Q.eval t|) :
    Q.degree = 0 :=
  degree_eq_zero_of_abs_eval_le_forall hsplit hcop
    (abs_eval_le_of_dense hg (dense_eval_ne_zero hQ) hbound)

end SAC

end

#print axioms SAC.dense_eval_ne_zero
#print axioms SAC.abs_eval_le_of_dense
#print axioms SAC.degree_eq_zero_of_abs_eval_le_forall
#print axioms SAC.degree_eq_zero_of_abs_eval_le
