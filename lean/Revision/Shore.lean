import Revision.Network
import Revision.Subdivision

namespace Revision.Network
noncomputable section
variable {V : Type}

-- A function constant along all edges of a shore must be constant there.
-- Edge orientation and duplicate edges have no effect on this condition.
def Respects (R : V → V → Prop) (z y : V → ℝ) :=
  ∀ i j, R i j → z i = z j → y i = y j

def Bonds (R : V → V → Prop) : Set (V → ℝ) :=
  {z | (∀ i, z i = 0 ∨ z i = 1) ∧ (∃ i j, z i ≠ z j) ∧
    ∀ y, Respects R z y → ∀ i j, z i = z j → y i = y j}

def Connected (R : V → V → Prop) :=
  ∀ y : V → ℝ, (∀ i j, R i j → y i = y j) → ∀ i j, y i = y j

def edge (R : V → V → Prop) (a b i j : V) := R i j ∨ (i = a ∧ j = b)
def path (R : V → V → Prop) (a b : V) : Option V → Option V → Prop
  | some i, some j => R i j
  | some i, none => i = a ∨ i = b
  | none, _ => False

private theorem singleton (R : V → V → Prop) (a b : V) (hr : Connected R)
    (z : Option V → ℝ) (bit : ∀ i, z i = 0 ∨ z i = 1)
    (flat : ∀ i j, z (some i) = z (some j)) (ne : z none ≠ z (some a)) :
    z ∈ Bonds (path R a b) := by
  refine ⟨bit, ⟨none, some a, ne⟩, ?_⟩
  intro y hy
  have same := hr (old y) (fun i j h => hy (some i) (some j) h (flat i j))
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (ne (h.trans (flat j a))).elim
  | some i =>
    cases j with
    | none => exact (ne (h.symm.trans (flat i a))).elim
    | some j => exact same i j

theorem split_bonds (R : V → V → Prop) (a b : V) (hr : Connected R) :
    Bonds (path R a b) = shores (Bonds (edge R a b)) a b := by
  ext z
  constructor
  · rintro ⟨bit,⟨u,v,huv⟩,conn⟩
    by_cases flat : ∀ i j, z (some i) = z (some j)
    · have ne : z none ≠ z (some a) := by
        intro he
        have all (i) : z i = z (some a) := by cases i; exact he; exact flat _ _
        exact huv ((all u).trans (all v).symm)
      rcases bit none with h | h
      · right; left
        funext i
        cases i with
        | none => simp [h, tip, put]
        | some i =>
          have hi := flat i a
          simp [tip, put]
          rcases bit (some a) with ha | ha <;> grind
      · left
        funext i
        cases i with
        | none => simp [h, tip, put]
        | some i =>
          have hi := flat i a
          simp [tip, put]
          rcases bit (some a) with ha | ha <;> grind
    push Not at flat
    obtain ⟨i,j,hij⟩ := flat
    have attach : z none = z (some a) ∨ z none = z (some b) := by
      by_contra! h
      have res : Respects (path R a b) z (tip V) := by
        rintro (_|s) (_|t) he hz <;> simp [path, tip, put] at *
        rcases he with rfl | rfl <;> grind
      have same (k : V) : z none ≠ z (some k) := by
        intro hk
        have e := conn _ res _ _ hk
        norm_num [tip, put] at e
      have si := same i
      have sj := same j
      rcases bit none with h0 | h0 <;> rcases bit (some i) with hi | hi <;>
        rcases bit (some j) with hj | hj <;> grind
    refine Or.inr (Or.inr ⟨⟨fun k => bit (some k), ⟨i,j,hij⟩, ?_⟩, attach⟩)
    intro y hy k l hkl
    let t := if z none = z (some a) then y a else y b
    have res : Respects (path R a b) z (put y t) := by
      rintro (_|s) (_|r) e he
      · contradiction
      · contradiction
      · change y s = t
        have ab : z (some a) = z (some b) → y a = y b :=
          hy a b (Or.inr ⟨rfl,rfl⟩)
        change s = a ∨ s = b at e
        unfold t
        split <;> grind
      · exact hy s r (Or.inl e) he
    exact conn _ res (some k) (some l) hkl
  · rintro (rfl | rfl | ⟨⟨bit, ⟨i,j,hij⟩, conn⟩, attach⟩)
    · apply singleton R a b hr
      · intro i; cases i <;> simp [tip, put]
      · intros; rfl
      · simp [tip, put]
    · apply singleton R a b hr
      · intro i; cases i <;> simp [tip, put]
      · intros; rfl
      · simp [tip, put]
    · refine ⟨?_, ⟨some i,some j,hij⟩, ?_⟩
      · rintro (_|k)
        · rcases attach with h | h <;> rw [h] <;> exact bit _
        · exact bit _
      intro y hy
      have ya : z (some a) = z none → y (some a) = y none :=
        hy (some a) none (Or.inl rfl)
      have yb : z (some b) = z none → y (some b) = y none :=
        hy (some b) none (Or.inr rfl)
      have res : Respects (edge R a b) (old z) (old y) := by
        rintro s t (e | ⟨rfl,rfl⟩) he
        · exact hy (some s) (some t) e he
        · unfold old at he ⊢
          grind
      have cc (s t : V) : z (some s) = z (some t) → y (some s) = y (some t) :=
        conn _ res s t
      have center (s : V) (hs : z none = z (some s)) : y none = y (some s) := by
        rcases attach with h | h
        · exact (ya h.symm).symm.trans (cc a s (h.symm.trans hs))
        · exact (yb h.symm).symm.trans (cc b s (h.symm.trans hs))
      rintro (_|s) (_|t) he
      · rfl
      · exact center _ he
      · exact (center _ he.symm).symm
      · exact cc _ _ he

#print axioms split_bonds
def initial : Bool → Bool → ℝ := fun i j => if i = j then 2 else -2

-- R is the adjacency relation after removing one copy of the chosen edge.
-- It can still contain that edge. Connected R expresses the nonbridge condition.
inductive Built : (V : Type) → (V → V → Prop) → (V → V → ℝ) → Prop where
  | pair : Built Bool (fun i j => i ≠ j) initial
  | duplicate {V R M} (a b : V) : R a b → Built V R M → Built V (edge R a b) M
  | split {V R M} [Fintype V] [DecidableEq V] (a b : V) : a ≠ b → Connected R →
      Built V (edge R a b) M → Built (Option V) (path R a b) (subdivide M a b)

private theorem pair_shores :
    Bonds (fun i j : Bool => i ≠ j) =
      {x | x = (fun i => if i then 1 else 0) ∨ x = (fun i => if i then 0 else 1)} := by
  ext x
  constructor
  · rintro ⟨bit,⟨i,j,ne⟩,_⟩
    have h : x true ≠ x false := by
      cases i <;> cases j <;> grind
    rcases bit true with ht | ht
    · right
      have hf := bit false
      funext i; cases i <;> simp <;> grind
    · left
      have hf := bit false
      funext i; cases i <;> simp <;> grind
  · rintro (rfl | rfl)
    all_goals
      refine ⟨?_, ⟨true,false,by norm_num⟩, ?_⟩
      · intro i; cases i <;> simp
      · intro y _ i j h
        cases i <;> cases j <;> simp_all

theorem as_system {R M} (net : Built V R M) : ∀ [_f : Fintype V],
    System V (Bonds R) (form M) := by
  induction net with
  | pair =>
    suffices hs : System Bool (Bonds fun i j => i ≠ j) (form initial) by
      intro f
      convert hs using 1
      exact congrArg (fun i => @form Bool i initial) (Subsingleton.elim _ _)
    have e : form initial = start := by
      funext x
      simp [form, initial, start]
      ring
    rw [e, pair_shores]
    exact System.base
  | @duplicate V R M a b hab _ ih =>
    intro f
    have eq : edge R a b = R := by
      funext i j
      apply propext
      exact ⟨by rintro (h | ⟨rfl,rfl⟩); exact h; exact hab, Or.inl⟩
    rw [eq]
    exact ih
  | @split V R M fin inst a b hab hr _ ih =>
    have eq : form (subdivide M a b) = step (form M) a b := funext (form_update M a b)
    have ss : System (Option V) (Bonds (path R a b)) (form (subdivide M a b)) := by
      rw [eq, split_bonds R a b hr]
      exact System.split a b hab ih
    intro f
    convert ss using 1
    exact congrArg (fun i => @form (Option V) i (subdivide M a b)) (Subsingleton.elim _ _)

theorem graph_psd {R M} (net : Built V R M) [Fintype V] :
    (∃ F, Laws F ∧ (∀ x ∈ Bonds R, F x = 2) ∧ (∀ x, 0 ≤ F x)) ↔
       ∀ x, 0 ≤ form M x :=
  psd_test (as_system net)

#print axioms graph_psd
end
end Revision.Network
