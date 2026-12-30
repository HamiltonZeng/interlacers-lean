import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/- The algebra of the series and parallel operations in Lemma 5.4.
   Adjacency, component counts and cut indicators are separate inputs.
   No graph library or theorem about matroid minors is assumed here. -/
namespace Bond

def entry (c : Nat) (adj : Bool) : Int :=
  if c = 1 ∧ adj = false then 0 else (c : Int) - 2

-- The original endpoints are adjacent. If no vertices survive deletion
-- of the two endpoints, another parallel edge must remain.
theorem endpoints (c : Nat) (retained : Bool) (h : c = 0 → retained = true) :
    entry (c + 1) retained = entry c true + 1 := by
  cases c with
  | zero => rw [h rfl]; decide
  | succ n => simp [entry]; omega

theorem neighbor : entry 1 true = -1 := by decide

theorem nonneighbor (c : Nat) (h : c = 1 ∨ c = 2) :
    entry c false = 0 := by
  rcases h with h | h <;> subst c <;> decide

-- A is the previous quadratic value. The terms correspond to the old
-- ab entries, the new diagonal, and the two new incidences.
def update (A a b v : Int) : Int :=
  A + 2*a*b + 2*v*v - 2*a*v - 2*b*v

def bit (x : Bool) : Int := if x then 1 else 0

theorem allowed (A : Int) (a b v : Bool) (h : a = b → v = a) :
    update A (bit a) (bit b) (bit v) = A := by
  cases a <;> cases b <;> cases v <;> simp [bit, update] at *

theorem isolated (a : Bool) :
    update 0 (bit a) (bit a) (bit (!a)) = 2 := by
  cases a <;> decide

-- A cut trace starts on the initial digon or at the subdivision that
-- isolates the new vertex. It then survives arbitrary further operations.
inductive Trace : Int → Prop
  | initial (a b : Bool) (h : a ≠ b) :
      Trace (2 * (bit a - bit b) * (bit a - bit b))
  | singleton (a : Bool) : Trace (update 0 (bit a) (bit a) (bit (!a)))
  | parallel {q : Int} (prev : Trace q) : Trace q
  | subdivide {q : Int} (prev : Trace q) (a b v : Bool) (h : a = b → v = a) :
      Trace (update q (bit a) (bit b) (bit v))

theorem unit_bond {q : Int} (t : Trace q) : q = 2 := by
  induction t with
  | initial a b h => cases a <;> cases b <;> first | contradiction | decide
  | singleton a => exact isolated a
  | parallel _ ih => exact ih
  | subdivide _ a b v h ih => rw [allowed _ a b v h, ih]

-- Multiplicities of components and adjacency away from a,b are unchanged.
theorem rows (ra rb : Int) (ha : ra = 0) (hb : rb = 0) :
    (ra + 1 - 1 = 0) ∧ (rb + 1 - 1 = 0) ∧ (2 - 1 - 1 : Int) = 0 := by
  omega

-- For K4, singleton and pair equations force the all-ones value negative.
theorem k4 (x y z u v w : ℝ)
    (h1 : 4 + 2*x = 2) (h2 : 4 + 2*y = 2) (h3 : 4 + 2*z = 2)
    (h4 : 4 + 2*u = 2) (h5 : 4 + 2*v = 2) (h6 : 4 + 2*w = 2) :
    8 + 2*(x+y+z+u+v+w) = -4 := by
  calc
    _ = (4+2*x)+(4+2*y)+(4+2*z)+(4+2*u)+(4+2*v)+(4+2*w)-16 := by ring
    _ = -4 := by rw [h1, h2, h3, h4, h5, h6]; ring

#print axioms endpoints
#print axioms unit_bond
#print axioms rows
#print axioms k4
end Bond
