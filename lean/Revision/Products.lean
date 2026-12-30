import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Revision
open Complex

def UpperStable (p h : ℂ) : Prop := ∀ w : ℂ, 0 < w.im → p + w*h ≠ 0

private theorem neg_inv_im {z : ℂ} (hz : 0 < z.im) : 0 < (-z⁻¹).im := by
  have ne : z ≠ 0 := by intro h; simp [h] at hz
  rw [neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hz (normSq_pos.mpr ne)

theorem stable_ratio {p h : ℂ} (hp : p ≠ 0) :
    UpperStable p h ↔ (h / p).im ≤ 0 := by
  constructor
  · intro hs
    by_contra! pos
    have hn : h ≠ 0 := by intro e; simp [e] at pos
    apply hs _ (neg_inv_im pos)
    rw [inv_div]
    field_simp
    ring
  · intro hle w hw he
    have nw : w ≠ 0 := by intro e; simp [e] at hw
    have eq : h / p = -w⁻¹ := by
      field_simp
      linear_combination he
    rw [eq] at hle
    exact (neg_inv_im hw).not_ge hle

variable {I : Type} [Fintype I] [DecidableEq I]

-- Pointwise identity for the old bases and sets deficient in one component.
theorem product_ratio (p h : I → ℂ) (hp : ∀ i, p i ≠ 0) :
    UpperStable (∏ j, p j) (∑ j, h j * ∏ k ∈ Finset.univ.erase j, p k) ↔
      (∑ j, (h j / p j).im) ≤ 0 := by
  have hprod : (∏ j, p j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hp j
  rw [stable_ratio hprod, Finset.sum_div, Complex.im_sum]
  have term (j : I) : (h j * ∏ k ∈ Finset.univ.erase j, p k) / (∏ k, p k) =
      h j / p j := by
    rw [div_eq_div_iff hprod (hp j), mul_assoc,
      Finset.prod_erase_mul _ p (Finset.mem_univ j)]
  simp only [term]

theorem stable_product (p h : I → ℂ) (hp : ∀ i, p i ≠ 0)
    (hs : ∀ i, UpperStable (p i) (h i)) :
    UpperStable (∏ j, p j) (∑ j, h j * ∏ k ∈ Finset.univ.erase j, p k) := by
  rw [product_ratio p h hp]
  exact Finset.sum_nonpos fun i _ => (stable_ratio (hp i)).mp (hs i)

#print axioms stable_ratio
#print axioms product_ratio
#print axioms stable_product

-- Homogeneity permits scaling the ratio in one component by any positive
-- factor. This recovers necessity without taking a boundary limit.
theorem direct_sum_iff {X : I → Type} (x₀ : ∀ i, X i)
    (p h : ∀ i, X i → ℂ) (hp : ∀ i y, p i y ≠ 0)
    (scale : ∀ i y (t : ℝ), 0 < t → ∃ w, (h i w / p i w).im = t * (h i y / p i y).im) :
    (∀ x : ∀ i, X i, UpperStable (∏ i, p i (x i))
      (∑ i, h i (x i) * ∏ j ∈ Finset.univ.erase i, p j (x j))) ↔
    (∀ i y, UpperStable (p i y) (h i y)) := by
  constructor
  · intro all i y
    rw [stable_ratio (hp i y)]
    by_contra! bad
    let f := fun j => (h j (x₀ j) / p j (x₀ j)).im
    let b := ∑ j ∈ Finset.univ.erase i, f j
    let a := (h i y / p i y).im
    have pos : 0 < (|b|+1) / a := div_pos (by positivity) bad
    obtain ⟨w,hw⟩ := scale i y _ pos
    rw [div_mul_cancel₀ _ bad.ne'] at hw
    let x := Function.update x₀ i w
    let g := fun j => (h j (x j) / p j (x j)).im
    have le : (∑ j, g j) ≤ 0 := (product_ratio (fun j => p j (x j)) (fun j => h j (x j))
      (fun j => hp j (x j))).mp (all x)
    have erase : (∑ j ∈ Finset.univ.erase i, g j) = b := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [g,f,x,(Finset.mem_erase.mp hj).1]
    have gi : g i = |b|+1 := by simpa [g,x] using hw
    rw [← Finset.sum_erase_add _ g (Finset.mem_univ i),erase,gi] at le
    linarith [neg_le_abs b]
  · intro all x
    exact stable_product (fun i => p i (x i)) (fun i => h i (x i))
      (fun i => hp i _) (fun i => all i _)

#print axioms direct_sum_iff
end Revision
