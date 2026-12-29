import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Revision.Network
noncomputable section
variable {V : Type}

-- Conditions used on a real quadratic form with the constants in its radical.
structure Laws (Q : (V → ℝ) → ℝ) : Prop where
  zero : Q 0 = 0
  shift : ∀ x c, Q (fun i => x i + c) = Q x
  line : ∀ x y (t : ℝ), Q (x + t • y) =
    Q x + t * (Q (x+y) - Q x - Q y) + t^2 * Q y
  para : ∀ x y, Q (x+y) + Q (x-y) = 2*Q x + 2*Q y

theorem of_bilinear (B : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ x c, B (fun i => x i + c) (fun i => x i + c) = B x x) :
    Laws (fun x => B x x) where
  zero := by simp
  shift := h
  line := by
    intro x y t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  para := by
    intro x y
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring

def put (x : V → ℝ) (t : ℝ) : Option V → ℝ
  | none => t
  | some i => x i

def old (z : Option V → ℝ) := fun i => z (some i)
def lift (a : V) (x : V → ℝ) := put x (x a)
def tip (V : Type) : Option V → ℝ := put 0 1
def start (x : Bool → ℝ) := 2 * (x true - x false)^2
def step (Q : (V → ℝ) → ℝ) (a b : V) (z : Option V → ℝ) :=
  Q (old z) + 2 * (z (some a) - z none) * (z (some b) - z none)

-- The recursive family contains both orientations of every shore.
def shores (C : Set (V → ℝ)) (a b : V) : Set (Option V → ℝ) :=
  {z | z = tip V ∨ z = (fun i => 1 - tip V i) ∨
    (old z ∈ C ∧ (z none = z (some a) ∨ z none = z (some b)))}

inductive System : (V : Type) → Set (V → ℝ) → ((V → ℝ) → ℝ) → Prop where
  | base : System Bool {x | x = (fun i => if i then 1 else 0) ∨
      x = (fun i => if i then 0 else 1)} start
  | parallel {V C Q} : System V C Q → System V C Q
  | split {V C Q} (a b : V) : a ≠ b → System V C Q →
      System (Option V) (shores C a b) (step Q a b)

private theorem pull (F : (Option V → ℝ) → ℝ) (hf : Laws F) (a : V) :
    Laws (fun x => F (lift a x)) := by
  have add (x y : V → ℝ) : lift a (x+y) = lift a x + lift a y := by
    funext i; cases i <;> rfl
  constructor
  · have e : lift a 0 = 0 := by funext i; cases i <;> rfl
    rw [e, hf.zero]
  · intro x c
    have e : lift a (fun i => x i + c) = fun i => lift a x i + c := by
      funext i; cases i <;> rfl
    rw [e, hf.shift]
  · intro x y t
    have e : lift a (t • y) = t • lift a y := by funext i; cases i <;> rfl
    rw [add, e, add, hf.line]
  · intro x y
    have e : lift a (x-y) = lift a x - lift a y := by funext i; cases i <;> rfl
    rw [add, e, hf.para]

theorem canonical {C Q} (net : System V C Q) :
    Laws Q ∧ ∀ x ∈ C, Q x = 2 := by
  induction net with
  | base =>
    constructor
    · constructor
      · simp [start]
      · intro x c; unfold start; ring
      · intro x y t; simp [start]; ring
      · intro x y; simp [start]; ring
    · intro x hx
      rcases hx with rfl | rfl <;> norm_num [start]
  | parallel _ ih => exact ih
  | @split V C Q a b _ _ ih =>
    obtain ⟨l, h⟩ := ih
    have hstep : Laws (step Q a b) := by
      constructor
      · change Q 0 + 2 * ((0:ℝ)-0) * (0-0) = 0
        rw [l.zero]; ring
      · intro x c
        unfold step
        have e : old (fun i => x i + c) = fun i => old x i + c := rfl
        rw [e, l.shift]
        ring
      · intro x y t
        unfold step
        rw [show old (x+t • y) = old x + t • old y from rfl,
          show old (x+y) = old x + old y from rfl, l.line]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · intro x y
        unfold step
        rw [show old (x+y) = old x + old y from rfl,
          show old (x-y) = old x - old y from rfl]
        simp only [Pi.add_apply, Pi.sub_apply]
        linear_combination l.para (old x) (old y)
    refine ⟨hstep, ?_⟩
    intro z hz
    rcases hz with rfl | rfl | ⟨hx,he⟩
    · unfold step
      rw [show old (tip V) = 0 from rfl, l.zero]
      norm_num [tip, put]
    · unfold step
      have e : old (fun i => 1 - tip V i) = fun _ : V => (0:ℝ)+1 := by
        funext i; simp [old, tip, put]
      have ee := l.shift 0 1
      simp only [Pi.zero_apply] at ee
      rw [e, ee, l.zero]
      norm_num [tip, put]
    · unfold step
      rw [h _ hx]
      rcases he with e | e <;> rw [e] <;> ring
private theorem extension_unique (F G : (Option V → ℝ) → ℝ) (hf : Laws F) (hg : Laws G)
    (a b : V) (hab : a ≠ b) (tipEq : F (tip V) = G (tip V))
    (ha : ∀ x, F (lift a x) = G (lift a x))
    (hb : ∀ x, F (lift b x) = G (lift b x)) : F = G := by
  classical
  have diff (z : Option V → ℝ) (hne : z (some a) ≠ z (some b)) : F z = G z := by
    let x := old z
    let y := lift a x
    have e (w : Option V → ℝ) (hw : old w = x) :
        w = y + (w none - x a) • tip V := by
      funext i
      cases i with
      | none => simp [y, lift, put, tip]
      | some j => simpa [y, lift, put, tip, old] using congrFun hw j
    have he := hb x
    have eb : lift b x = y + (x b - x a) • tip V := e (lift b x) rfl
    rw [eb, hf.line, hg.line, tipEq] at he
    have ey : F y = G y := ha x
    rw [ey] at he
    have eq : F (y + tip V) = G (y + tip V) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (show x b ≠ x a from Ne.symm hne))
      linear_combination he
    rw [e z rfl, hf.line, hg.line, tipEq, ey, eq]
  funext z
  by_cases h : z (some a) = z (some b)
  · let w : Option V → ℝ := fun j => if j = some a then 1 else 0
    have hw : w (some a) ≠ w (some b) := by simp [w, Ne.symm hab]
    have p := diff (z+w) (by simp [h, hw])
    have m := diff (z-w) (by simp [h, hw])
    have f := hf.para z w
    rw [p, m, diff w hw] at f
    linarith [hg.para z w]
  · exact diff z h

theorem unique {C Q} (net : System V C Q) (F : (V → ℝ) → ℝ)
    (hf : Laws F) (unit : ∀ x ∈ C, F x = 2) : F = Q := by
  induction net with
  | base =>
    let w : Bool → ℝ := fun i => if i then 1 else 0
    have hw : F w = 2 := unit w (Or.inl rfl)
    funext x
    have e : (fun i => x i + (-x false)) = 0 + (x true - x false) • w := by
      funext i; cases i <;> simp [w, sub_eq_add_neg]
    have f := hf.shift x (-x false)
    rw [e, hf.line, zero_add, hw, hf.zero] at f
    unfold start
    linarith
  | parallel _ ih => exact ih F hf unit
  | @split V C Q a b hab net ih =>
    obtain ⟨hg,hval⟩ := canonical (System.split a b hab net)
    apply extension_unique F _ hf hg a b hab
    · exact (unit (tip V) (Or.inl rfl)).trans (hval _ (Or.inl rfl)).symm
    · have e := ih (fun x => F (lift a x)) (pull F hf a)
        (fun x hx => unit _ (Or.inr (Or.inr ⟨hx, Or.inl rfl⟩)))
      intro x
      exact (congrFun e x).trans (by simp [step, lift, put]; rfl)
    · have e := ih (fun x => F (lift b x)) (pull F hf b)
        (fun x hx => unit _ (Or.inr (Or.inr ⟨hx, Or.inr rfl⟩)))
      intro x
      exact (congrFun e x).trans (by simp [step, lift, put]; rfl)

theorem psd_test {C Q} (net : System V C Q) :
    (∃ F, Laws F ∧ (∀ x ∈ C, F x = 2) ∧ (∀ x, 0 ≤ F x)) ↔ ∀ x, 0 ≤ Q x := by
  constructor
  · rintro ⟨F,hf,hu,hp⟩
    rwa [← unique net F hf hu]
  · exact fun hp => ⟨Q, (canonical net).1, (canonical net).2, hp⟩

#print axioms canonical
#print axioms unique
#print axioms psd_test
end
end Revision.Network
