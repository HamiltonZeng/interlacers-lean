module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace SAC

open MvPolynomial

/-- Polynomial representing `P` evaluated along the `i`-th coordinate fixed to `t`. -/
noncomputable def slicePoly {ι : Type} [DecidableEq ι] (i : ι) (t : ℝ)
    (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  aeval (Function.update X i (C t)) P

lemma eval_slicePoly {ι : Type} [DecidableEq ι] (i : ι) (t : ℝ)
    (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    eval x (slicePoly i t P) = eval (Function.update x i t) P := by
  unfold slicePoly
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, eval_X, hp]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

/-- Cleared 3-point interpolation identity on affine slices, extended from `∏ k, U k` to all `x`. -/
theorem affine_slice_three_point_identity
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (P Q : MvPolynomial ι ℝ) (i : ι) (U : ι → Set ℝ) (hU : ∀ k, (U k).Infinite)
    (h : ∀ x : ι → ℝ, (∀ k, x k ∈ U k) →
      ∃ a b : ℝ, ∀ t : ℝ,
        eval (Function.update x i t) P = eval (Function.update x i t) Q * (a * t + b))
    (x : ι → ℝ) (t u v : ℝ) :
    eval (Function.update x i t) P * eval (Function.update x i u) Q *
        eval (Function.update x i v) Q * (v - u) =
      eval (Function.update x i t) Q *
        (eval (Function.update x i u) P * eval (Function.update x i v) Q * (v - t) +
          eval (Function.update x i v) P * eval (Function.update x i u) Q * (t - u)) := by
  let lhs : MvPolynomial ι ℝ :=
    slicePoly i t P * slicePoly i u Q * slicePoly i v Q * C (v - u)
  let rhs : MvPolynomial ι ℝ :=
    slicePoly i t Q *
      (slicePoly i u P * slicePoly i v Q * C (v - t) +
        slicePoly i v P * slicePoly i u Q * C (t - u))
  have hpoly : lhs = rhs := by
    apply MvPolynomial.funext_set U hU
    intro y hy
    simp only [lhs, rhs, map_mul, map_add, eval_C, eval_slicePoly]
    obtain ⟨a, b, hab⟩ := h y (fun k => hy k (Set.mem_univ k))
    rw [hab t, hab u, hab v]
    ring
  have heval := congrArg (eval x) hpoly
  simpa only [lhs, rhs, map_mul, map_add, eval_C, eval_slicePoly] using heval

/-- Continuation of generic affine slices of a rational function `P / Q` to any `x` and any
infinite set `V` avoiding the zeros of `Q` along the `i`-th slice. -/
theorem extend_affine_slices
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (P Q : MvPolynomial ι ℝ) (i : ι) (U : ι → Set ℝ) (hU : ∀ k, (U k).Infinite)
    (h : ∀ x : ι → ℝ, (∀ k, x k ∈ U k) →
      ∃ a b : ℝ, ∀ t : ℝ,
        eval (Function.update x i t) P = eval (Function.update x i t) Q * (a * t + b))
    (x : ι → ℝ) (V : Set ℝ) (hV : V.Infinite)
    (hQ : ∀ t ∈ V, eval (Function.update x i t) Q ≠ 0) :
    ∃ a b : ℝ, ∀ t ∈ V,
      eval (Function.update x i t) P / eval (Function.update x i t) Q = a * t + b := by
  obtain ⟨u, hu⟩ := hV.nonempty
  obtain ⟨v, hv, hvu_mem⟩ := (hV.sdiff (Set.finite_singleton u)).nonempty
  have hvu_ne : v ≠ u := by
    simpa [Set.mem_singleton_iff] using hvu_mem
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr hvu_ne
  have huQ : eval (Function.update x i u) Q ≠ 0 := hQ u hu
  have hvQ : eval (Function.update x i v) Q ≠ 0 := hQ v hv
  set Pu := eval (Function.update x i u) P
  set Qu := eval (Function.update x i u) Q
  set Pv := eval (Function.update x i v) P
  set Qv := eval (Function.update x i v) Q
  refine ⟨(Pv * Qu - Pu * Qv) / (Qu * Qv * (v - u)),
          (Pu * Qv * v - Pv * Qu * u) / (Qu * Qv * (v - u)), ?_⟩
  intro t ht
  have htQ : eval (Function.update x i t) Q ≠ 0 := hQ t ht
  have h3 := affine_slice_three_point_identity P Q i U hU h x t u v
  change eval (Function.update x i t) P * Qu * Qv * (v - u) =
    eval (Function.update x i t) Q * (Pu * Qv * (v - t) + Pv * Qu * (t - u)) at h3
  field_simp [htQ, huQ, hvQ, hvu]
  rw [h3]
  ring

end SAC

#print axioms SAC.extend_affine_slices
