import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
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
end Revision
