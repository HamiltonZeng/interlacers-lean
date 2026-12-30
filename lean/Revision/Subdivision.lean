import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.Ring

namespace Revision

variable {V : Type} [Fintype V] [DecidableEq V]

-- none denotes the inserted vertex, some i denotes old vertex i.
def subdivide (M : V → V → ℝ) (a b : V) : Option V → Option V → ℝ
  | none, none => 2
  | none, some j => -(if j = a then 1 else 0) - (if j = b then 1 else 0)
  | some i, none => -(if i = a then 1 else 0) - (if i = b then 1 else 0)
  | some i, some j => M i j +
      (if i = a then (if j = b then 1 else 0) else 0) +
      (if i = b then (if j = a then 1 else 0) else 0)

def form (M : V → V → ℝ) (x : V → ℝ) :=
  ∑ i, x i * ∑ j, M i j * x j

theorem row_update (M : V → V → ℝ) (a b : V) (x : Option V → ℝ) (i : V) :
    (∑ j, subdivide M a b (some i) j * x j) =
    (∑ j, M i j * x (some j)) +
      (if i = a then x (some b) - x none else 0) +
      (if i = b then x (some a) - x none else 0) := by
  by_cases h : i = a <;> by_cases k : i = b <;>
    simp [Fintype.sum_option, subdivide, add_mul, Finset.sum_add_distrib,
      ite_mul, h, k] <;> split_ifs <;> ring

theorem new_row (M : V → V → ℝ) (a b : V) (x : Option V → ℝ) :
    (∑ j, subdivide M a b none j * x j) = 2*x none - x (some a) - x (some b) := by
  simp [Fintype.sum_option, subdivide, sub_mul, Finset.sum_sub_distrib,
    ite_mul, Finset.sum_neg_distrib]
  ring

theorem row_sums (M : V → V → ℝ) (a b : V) (h : ∀ i, ∑ j, M i j = 0)
    (i : Option V) : ∑ j, subdivide M a b i j = 0 := by
  cases i with
  | none => simpa [show (2:ℝ) - 1 - 1 = 0 by ring] using new_row M a b (fun _ => 1)
  | some i => simpa [h] using row_update M a b (fun _ => 1) i

theorem form_update (M : V → V → ℝ) (a b : V) (x : Option V → ℝ) :
    form (subdivide M a b) x = form M (fun i => x (some i)) +
      2*(x (some a) - x none)*(x (some b) - x none) := by
  unfold form
  rw [Fintype.sum_option, new_row]
  simp_rw [row_update, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  simp
  ring

theorem unchanged (M : V → V → ℝ) (a b : V) (x : Option V → ℝ)
    (h : x (some a) = x none ∨ x (some b) = x none) :
    form (subdivide M a b) x = form M (fun i => x (some i)) := by
  rw [form_update]
  rcases h with h | h <;> simp [h]

#print axioms row_sums
#print axioms form_update
#print axioms unchanged
end Revision
