module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace SAC

/-- Existence of two distinct elements in an infinite set. -/
private lemma exists_two_mem_of_infinite {α : Type*} {s : Set α} (hs : s.Infinite) :
    ∃ u ∈ s, ∃ v ∈ s, v ≠ u := by
  obtain ⟨u, hu⟩ := hs.nonempty
  by_contra h
  apply hs
  exact (Set.finite_singleton u).subset fun x hx => by
    by_contra hne
    exact h ⟨u, hu, x, hx, hne⟩

/-- Evaluating a polynomial obtained by specializing all coordinates except `i` of a
multivariate polynomial agrees with evaluating the multivariate polynomial at the updated point. -/
private lemma eval_eval₂_update {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    Polynomial.eval t
        (MvPolynomial.eval₂ Polynomial.C
          (Function.update (fun k => Polynomial.C (x k)) i Polynomial.X) p) =
      MvPolynomial.eval (Function.update x i t) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    simp [MvPolynomial.eval₂_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p k hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X,
      Polynomial.eval_mul, hp]
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]

/-- If a multivariate polynomial over `ℝ` vanishes on a product of infinite sets `∏ i, U i`,
then it vanishes on all of `ι → ℝ`, hence is zero. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_box
    {ι : Type} [Finite ι] [DecidableEq ι]
    (U : ι → Set ℝ) (hU : ∀ i, (U i).Infinite)
    (p : MvPolynomial ι ℝ)
    (hp : ∀ x : ι → ℝ, (∀ i, x i ∈ U i) → MvPolynomial.eval x p = 0) :
    p = 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hS : ∀ S : Finset ι, ∀ x : ι → ℝ, (∀ i, i ∉ S → x i ∈ U i) → MvPolynomial.eval x p = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      exact hp x fun i => hx i (Finset.notMem_empty i)
    | @insert i S hi ih =>
      intro x hx
      let g : Polynomial ℝ :=
        MvPolynomial.eval₂ Polynomial.C
          (Function.update (fun k => Polynomial.C (x k)) i Polynomial.X) p
      have hg_eval : ∀ t : ℝ, Polynomial.eval t g = MvPolynomial.eval (Function.update x i t) p :=
        fun t => eval_eval₂_update p x i t
      have hg_zero : g = 0 := by
        by_contra hgne
        have hsub : U i ⊆ (g.roots.toFinset : Set ℝ) := by
          intro t ht
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hgne, Polynomial.IsRoot,
            hg_eval]
          apply ih
          intro k hkS
          by_cases hki : k = i
          · subst hki
            simpa using ht
          · rw [Function.update_of_ne hki]
            exact hx k (by simp [hki, hkS])
        exact hU i ((Finset.finite_toSet _).subset hsub)
      have h0 : Polynomial.eval (x i) g = 0 := by simp [hg_zero]
      rw [hg_eval, Function.update_eq_self] at h0
      exact h0
  have : Infinite ℝ := Infinite.of_injective Nat.cast Nat.cast_injective
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact hS Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

/-- Box interpolation on a finite active set `S : Finset ι` relative to an arbitrary base point `y`
in the box `∏ i, U i`. -/
theorem exists_mvPolynomial_eval_eq_piecewise
    {ι : Type} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ)
    (U : ι → Set ℝ)
    (hU : ∀ i, (U i).Infinite)
    (haff : ∀ i x, (∀ k, x k ∈ U k) →
      ∃ a b : ℝ, ∀ t ∈ U i, f (Function.update x i t) = a * t + b)
    (S : Finset ι) :
    ∀ y : ι → ℝ, (∀ k, y k ∈ U k) →
      ∃ R : MvPolynomial ι ℝ, ∀ x : ι → ℝ, (∀ k, x k ∈ U k) →
        MvPolynomial.eval x R = f (S.piecewise x y) := by
  induction S using Finset.induction_on with
  | empty =>
    intro y _
    refine ⟨MvPolynomial.C (f y), fun x _ => ?_⟩
    have hpw : (∅ : Finset ι).piecewise x y = y := by
      funext k
      simp [Finset.piecewise]
    rw [MvPolynomial.eval_C, hpw]
  | @insert i S hi ih =>
    intro y hy
    obtain ⟨u, hu, v, hv, hvu⟩ := exists_two_mem_of_infinite (hU i)
    have hyu : ∀ k, Function.update y i u k ∈ U k := by
      intro k
      by_cases hk : k = i
      · subst hk; simpa using hu
      · rw [Function.update_of_ne hk]; exact hy k
    have hyv : ∀ k, Function.update y i v k ∈ U k := by
      intro k
      by_cases hk : k = i
      · subst hk; simpa using hv
      · rw [Function.update_of_ne hk]; exact hy k
    obtain ⟨Ru, hRu⟩ := ih (Function.update y i u) hyu
    obtain ⟨Rv, hRv⟩ := ih (Function.update y i v) hyv
    refine ⟨Ru + MvPolynomial.C (v - u)⁻¹ * (MvPolynomial.X i - MvPolynomial.C u) * (Rv - Ru), ?_⟩
    intro x hx
    let z : ι → ℝ := (insert i S).piecewise x y
    have hz : ∀ k, z k ∈ U k := by
      intro k
      dsimp only [z, Finset.piecewise]
      split_ifs
      · exact hx k
      · exact hy k
    have hupd : ∀ t : ℝ, Function.update z i t = S.piecewise x (Function.update y i t) := by
      intro t
      funext k
      by_cases hk : k = i
      · subst hk
        simp [Finset.piecewise, hi]
      · simp [z, Finset.piecewise, hk]
    have hzx : Function.update z i (x i) = z := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [z]
      · simp [hk]
    obtain ⟨a, b, hab⟩ := haff i z hz
    have hfz : f z = a * x i + b := by
      rw [← hzx]
      exact hab (x i) (hx i)
    have hfRu : MvPolynomial.eval x Ru = a * u + b := by
      rw [hRu x hx, ← hupd u]
      exact hab u hu
    have hfRv : MvPolynomial.eval x Rv = a * v + b := by
      rw [hRv x hx, ← hupd v]
      exact hab v hv
    have hvu0 : v - u ≠ 0 := sub_ne_zero.mpr hvu
    simp only [map_add, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, hfRu, hfRv]
    change (a * u + b) + (v - u)⁻¹ * (x i - u) * ((a * v + b) - (a * u + b)) = f z
    rw [hfz]
    field_simp [hvu0]
    ring

/-- Box interpolation: a function on `ι → ℝ` that is coordinatewise affine on a box `∏ i, U i`
of infinite sets agrees on that box with a multivariate polynomial. -/
theorem exists_mvPolynomial_eval_eq_on_box
    {ι : Type} [Finite ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ)
    (U : ι → Set ℝ)
    (hU : ∀ i, (U i).Infinite)
    (haff : ∀ i x, (∀ k, x k ∈ U k) →
      ∃ a b : ℝ, ∀ t ∈ U i, f (Function.update x i t) = a * t + b) :
    ∃ R : MvPolynomial ι ℝ, ∀ x : ι → ℝ, (∀ k, x k ∈ U k) →
      MvPolynomial.eval x R = f x := by
  have : Fintype ι := Fintype.ofFinite ι
  let y : ι → ℝ := fun k => (hU k).nonempty.some
  have hy : ∀ k, y k ∈ U k := fun k => (hU k).nonempty.some_mem
  obtain ⟨R, hR⟩ := exists_mvPolynomial_eval_eq_piecewise f U hU haff Finset.univ y hy
  refine ⟨R, fun x hx => ?_⟩
  have hpw : (Finset.univ : Finset ι).piecewise x y = x := by
    funext k
    simp [Finset.piecewise]
  simpa [hpw] using hR x hx

/-- Multivariate denominator removal by box interpolation. -/
theorem mvPolynomial_denominator_removal
    {ι : Type} [Finite ι] [DecidableEq ι]
    (P Q : MvPolynomial ι ℝ)
    (f : (ι → ℝ) → ℝ)
    (U : ι → Set ℝ)
    (hU : ∀ i, (U i).Infinite)
    (hPQ : ∀ x : ι → ℝ, (∀ i, x i ∈ U i) → MvPolynomial.eval x P = MvPolynomial.eval x Q * f x)
    (haff : ∀ i x, (∀ k, x k ∈ U k) →
      ∃ a b : ℝ, ∀ t ∈ U i, f (Function.update x i t) = a * t + b) :
    ∃ R : MvPolynomial ι ℝ, P = Q * R := by
  obtain ⟨R, hR⟩ := exists_mvPolynomial_eval_eq_on_box f U hU haff
  refine ⟨R, ?_⟩
  have hzero : P - Q * R = 0 := by
    apply mvPolynomial_eq_zero_of_eval_eq_zero_on_box U hU
    intro x hx
    simp only [map_sub, map_mul, hPQ x hx, hR x hx, sub_self]
  exact sub_eq_zero.mp hzero

#print axioms mvPolynomial_denominator_removal

end SAC
