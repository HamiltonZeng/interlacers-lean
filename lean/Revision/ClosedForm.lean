import Revision.Deletion
import Revision.MatrixCriterion

namespace Revision.Network
noncomputable section
open scoped Classical
open Module Matrix
variable {V : Type}

def entry (R : V → V → Prop) (i j : V) : ℝ :=
  if i = j then 2
  else if count R i j = 1 ∧ ¬(R i j ∨ R j i) then 0
  else (count R i j : ℝ) - 2

theorem entry_comm (R : V → V → Prop) (i j : V) : entry R i j = entry R j i := by
  unfold entry
  rw [count_comm R j i]
  split_ifs <;> grind

private theorem start_entry : initial = entry (fun i j : Bool => i ≠ j) := by
  funext i j
  by_cases he : i = j
  · simp [initial,entry,he]
  have z : count (fun i j : Bool => i ≠ j) i j = 0 := by
    have : Subsingleton (labels (fun i j : Bool => i ≠ j) i j) := by
      constructor
      intro x y
      apply Subtype.ext
      funext k
      have e : k = i ∨ k = j := by cases i <;> cases j <;> cases k <;> grind
      rcases e with rfl | rfl
      · exact x.property.1.trans y.property.1.symm
      · exact x.property.2.1.trans y.property.2.1.symm
    exact Module.finrank_zero_of_subsingleton
  simp [initial,entry,he,z]

variable [Fintype V]

private theorem retained (R : V → V → Prop) (a b : V)
    (hab : a ≠ b) (hr : Connected R) (h : count (edge R a b) a b = 0) :
    R a b ∨ R b a := by
  have cover (i : V) : i = a ∨ i = b := by
    by_contra! e
    exact (count_pos (edge R a b) (show avoids a b i from e)).ne' h
  by_contra ne
  let y := fun i : V => if i = a then (1:ℝ) else 0
  have hy : ∀ i j, R i j → y i = y j := by
    intro i j he
    have hi := cover i
    have hj := cover j
    grind
  have e := hr y hy a b
  simp [y,Ne.symm hab] at e

private theorem increment (R : V → V → Prop) (a b : V)
    (hab : a ≠ b) (hr : Connected R) :
    entry (path R a b) (some a) (some b) = entry (edge R a b) a b + 1 := by
  have hc : count (path R a b) (some a) (some b) = count (edge R a b) a b + 1 := by
    rw [old_count]
    simp [avoids]
  have special : ¬(count (path R a b) (some a) (some b) = 1 ∧
      ¬(path R a b (some a) (some b) ∨ path R a b (some b) (some a))) := by
    rintro ⟨he,hn⟩
    exact hn (retained R a b hab hr (by omega))
  unfold entry
  rw [ite_eq_right (by simpa using hab : some a ≠ some b), ite_eq_right special, ite_eq_right hab,
      ite_eq_right (by simp [edge]), hc, Nat.cast_add, Nat.cast_one]
  ring

theorem update_entry [DecidableEq V] (R : V → V → Prop) (a b : V)
    (hab : a ≠ b) (hr : Connected R) (rob : Robust (edge R a b)) :
    subdivide (entry (edge R a b)) a b = entry (path R a b) := by
  have new (u : V) : entry (path R a b) none (some u) =
      -(if u = a then 1 else 0) - (if u = b then 1 else 0) := by
    obtain ⟨hp,hl,he⟩ := new_count R a b u hab rob
    by_cases hu : u = a ∨ u = b
    · have e := he hu
      rcases hu with rfl | rfl <;> norm_num [entry,e,path,hab,Ne.symm hab]
    · have hu' := not_or.mp hu
      have cases : count (path R a b) none (some u) = 1 ∨
          count (path R a b) none (some u) = 2 := by omega
      rcases cases with h | h <;> norm_num [entry,h,path,hu'.1,hu'.2]
  funext i j
  cases i with
  | none =>
    cases j with
    | none => simp [subdivide,entry]
    | some j => exact (new j).symm
  | some i =>
    cases j with
    | none => rw [entry_comm]; exact (new i).symm
    | some j =>
      by_cases same : i = j
      · subst j
        by_cases h : i = a
        · subst i; simp [subdivide,entry,hab]
        · simp [subdivide,entry,h]
      by_cases fwd : i = a ∧ j = b
      · obtain ⟨rfl,rfl⟩ := fwd
        simp [subdivide,increment R i j hab hr,hab]
      by_cases rev : i = b ∧ j = a
      · obtain ⟨rfl,rfl⟩ := rev
        rw [entry_comm (path R j i), increment R j i hab hr]
        simp [subdivide,entry_comm (edge R j i) i j,same]
      have valid : ¬(¬avoids i j a ∧ ¬avoids i j b) := by unfold avoids; grind
      have hc := old_count R a b i j
      rw [ite_eq_right valid, add_zero] at hc
      have e : subdivide (entry (edge R a b)) a b (some i) (some j) =
          entry (edge R a b) i j := by
        simp only [subdivide]
        split_ifs <;> first | ring1 | grind
      rw [e]
      simp only [entry,hc,path,edge,Option.some.injEq]
      have back : ¬(j = a ∧ i = b) := fun h => rev h.symm
      simp [fwd,back]

omit [Fintype V] in
theorem closed_form {R M} (net : Built V R M) : M = entry R := by
  induction net with
  | pair => exact start_entry
  | @duplicate V R M a b hab _ ih =>
    have e : edge R a b = R := by
      funext i j
      apply propext
      exact ⟨by rintro (h | ⟨rfl,rfl⟩); exact h; exact hab, Or.inl⟩
    rw [e]; exact ih
  | split a b hab hr prev ih =>
    rw [ih]
    exact update_entry _ _ _ hab hr (robust prev)

theorem deletion_criterion {R M} (net : Built V R M) :
    (∃ H : Matrix V V ℝ, H.PosSemidef ∧ H *ᵥ (1 : V → ℝ) = 0 ∧
      ∀ x ∈ Bonds R, x ⬝ᵥ H *ᵥ x = 2) ↔ (Matrix.of (entry R)).PosSemidef := by
  rw [matrix_criterion net, closed_form net]

#print axioms update_entry
#print axioms closed_form
#print axioms deletion_criterion
end
end Revision.Network
