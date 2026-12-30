import Revision.Shore
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Revision.Network
noncomputable section
open Module LinearMap
open scoped Classical
variable {V : Type}

def avoids (u v i : V) := i ≠ u ∧ i ≠ v

-- A function on the deletion is extended by zero at the deleted vertices.
-- A free scalar on each component makes the dimension the component count.
def labels (R : V → V → Prop) (u v : V) : Submodule ℝ (V → ℝ) where
  carrier := {x | x u = 0 ∧ x v = 0 ∧
    ∀ i j, avoids u v i → avoids u v j → R i j → x i = x j}
  zero_mem' := ⟨rfl,rfl,fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨h,k,l⟩ ⟨a,b,c⟩
    refine ⟨by simp [h,a],by simp [k,b],?_⟩
    intro i j hi hj e
    simp [l i j hi hj e,c i j hi hj e]
  smul_mem' := by
    rintro t x ⟨h,k,l⟩
    refine ⟨by simp [h],by simp [k],?_⟩
    intro i j hi hj e
    simp [l i j hi hj e]

def count (R : V → V → Prop) (u v : V) := finrank ℝ (labels R u v)

theorem count_comm (R : V → V → Prop) (u v : V) : count R u v = count R v u := by
  have e : labels R u v = labels R v u := by
    ext x
    constructor <;> rintro ⟨h,k,l⟩ <;>
      exact ⟨k,h,fun i j hi hj f => l i j hi.symm hj.symm f⟩
  rw [count,count,e]

def Robust (R : V → V → Prop) :=
  ∀ u (x : V → ℝ), (∀ i j, i ≠ u → j ≠ u → R i j → x i = x j) →
    ∀ i j, i ≠ u → j ≠ u → x i = x j

theorem robust {R M} (net : Built V R M) : Robust R := by
  induction net with
  | pair =>
    intro u x _ i j hi hj
    cases i <;> cases j <;> cases u <;> grind
  | duplicate _ _ _ _ ih =>
    intro u x hx
    exact ih u x fun i j hi hj e => hx i j hi hj (Or.inl e)
  | @split V R M _ _ a b hab hr _ ih =>
    rintro (_|u) x hx
    · have e := hr (old x) (fun i j h => hx (some i) (some j) (by simp) (by simp) h)
      rintro (_|i) (_|j) hi hj <;> first | contradiction | exact e i j
    · have attach (i : V) (hi : i ≠ u) (h : i = a ∨ i = b) : x (some i) = x none :=
        hx _ _ (by simpa using hi) (by simp) h
      have e := ih u (old x) (by
        rintro i j hi hj (h | ⟨rfl,rfl⟩)
        · exact hx (some i) (some j) (by simpa using hi) (by simpa using hj) h
        · exact (attach i hi (Or.inl rfl)).trans (attach j hj (Or.inr rfl)).symm)
      have all (i : Option V) (hi : i ≠ some u) : x i = x none := by
        cases i with
        | none => rfl
        | some i =>
          have ne : i ≠ u := by simpa using hi
          by_cases h : a = u
          · have hb : b ≠ u := by grind
            exact (e i b ne hb).trans (attach b hb (Or.inr rfl))
          · exact (e i a ne h).trans (attach a h (Or.inl rfl))
      exact fun i j hi hj => (all i hi).trans (all j hj).symm

theorem count_pos [Finite V] (R : V → V → Prop) {u v k : V} (h : avoids u v k) :
    0 < count R u v := by
  classical
  let x : V → ℝ := fun j => if avoids u v j then 1 else 0
  have hx : x ∈ labels R u v := by
    refine ⟨by simp [x,avoids], by simp [x,avoids],?_⟩
    intro i j hi hj _
    simp [x,hi,hj]
  have hn : (⟨x,hx⟩ : labels R u v) ≠ 0 := by
    intro e
    have ee := congrFun (congrArg Subtype.val e) k
    simp [x,h] at ee
  have : Nontrivial (labels R u v) := ⟨_,_,hn⟩
  exact finrank_pos

variable [Fintype V]

-- Restrict a labeling to the old vertices. Its only possible extra
-- degree of freedom is the newly isolated subdivision vertex.
theorem old_count (R : V → V → Prop) (a b u v : V) :
    count (path R a b) (some u) (some v) = count (edge R a b) u v +
      (if (¬ avoids u v a ∧ ¬ avoids u v b) then 1 else 0) := by
  classical
  let S := labels (path R a b) (some u) (some v)
  let T := labels (edge R a b) u v
  have av (k : V) : avoids (some u) (some v) (some k) ↔ avoids u v k := by simp [avoids]
  have fresh : avoids (some u) (some v) none := by simp [avoids]
  have att (x : S) (k : V) (hk : avoids u v k) (he : k = a ∨ k = b) :
      x.val (some k) = x.val none :=
    x.property.2.2 _ _ ((av k).mpr hk) fresh he
  have mem (x : S) : old x.val ∈ T := by
    refine ⟨x.property.1,x.property.2.1,?_⟩
    rintro i j hi hj (e | ⟨rfl,rfl⟩)
    · exact x.property.2.2 _ _ ((av i).mpr hi) ((av j).mpr hj) e
    · exact (att x i hi (Or.inl rfl)).trans (att x j hj (Or.inr rfl)).symm
  let P : S →ₗ[ℝ] T :=
    { toFun := fun x => ⟨old x.val,mem x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have onto : Function.Surjective P := by
    intro y
    let t := if avoids u v a then y.val a else y.val b
    have m : put y.val t ∈ S := by
      refine ⟨y.property.1,y.property.2.1,?_⟩
      rintro (_|i) (_|j) hi hj e
      · contradiction
      · contradiction
      · have h := (av i).mp hi
        change i = a ∨ i = b at e
        have ab : avoids u v a → avoids u v b → y.val a = y.val b :=
          fun ha hb => y.property.2.2 _ _ ha hb (Or.inr ⟨rfl,rfl⟩)
        change y.val i = t
        unfold t
        split <;> grind
      · exact y.property.2.2 _ _ ((av i).mp hi) ((av j).mp hj) (Or.inl e)
    exact ⟨⟨_,m⟩,rfl⟩
  have nul (x : ker P) (k : V) : x.val.val (some k) = 0 :=
    congrFun (congrArg Subtype.val (mem_ker.mp x.property)) k
  let f : ker P →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.val.val none
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | none => exact e
    | some k => exact (nul x k).trans (nul y k).symm
  have dim := P.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr onto, finrank_top] at dim
  change finrank ℝ S = finrank ℝ T + _
  rw [← dim]
  congr 1
  split
  · next h =>
      have ht : tip V ∈ S := by
        refine ⟨rfl,rfl,?_⟩
        rintro (_|i) (_|j) hi hj e
        · contradiction
        · contradiction
        · change i = a ∨ i = b at e
          have hu := (av i).mp hi
          grind
        · rfl
      let x : ker P := ⟨⟨_,ht⟩,mem_ker.mpr rfl⟩
      have surj : Function.Surjective f := fun t =>
        ⟨t • x, by rw [map_smul, show f x = 1 from rfl, smul_eq_mul, mul_one]⟩
      simpa using (LinearEquiv.ofBijective f ⟨inj,surj⟩).finrank_eq
  · next h =>
      have z (x : ker P) : f x = 0 := by
        by_cases ha : avoids u v a
        · exact (att x.val a ha (Or.inl rfl)).symm.trans (nul x a)
        · have hb : avoids u v b := by tauto
          exact (att x.val b hb (Or.inr rfl)).symm.trans (nul x b)
      have : Subsingleton (ker P) := ⟨fun x y => inj ((z x).trans (z y).symm)⟩
      exact Module.finrank_zero_of_subsingleton

theorem new_count (R : V → V → Prop) (a b u : V) (hab : a ≠ b)
    (rob : Robust (edge R a b)) :
    let c := count (path R a b) none (some u)
    0 < c ∧ c ≤ 2 ∧ ((u = a ∨ u = b) → c = 1) := by
  let S := labels (path R a b) none (some u)
  let ev : V → S →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun x => x.val (some i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨k,hk,hk'⟩ : ∃ k : V, k ≠ u ∧ (k = a ∨ k = b) := by
    by_cases h : a = u
    · exact ⟨b,by grind, Or.inr rfl⟩
    · exact ⟨a,h,Or.inl rfl⟩
  have pos : 0 < finrank ℝ S := count_pos _ (k := some k) (by simp [avoids,hk])
  have zero (x : S) (ha : ev a x = 0) (hb : ev b x = 0) : x = 0 := by
    have same := rob u (old x.val) (by
      rintro i j hi hj (e | ⟨rfl,rfl⟩)
      · exact x.property.2.2 (some i) (some j) (by simp [avoids, hi])
          (by simp [avoids, hj]) e
      · exact ha.trans hb.symm)
    apply Subtype.ext
    funext i
    cases i with
    | none => exact x.property.1
    | some i =>
      by_cases h : i = u
      · subst i; exact x.property.2.1
      · have z : ev k x = 0 := by rcases hk' with e | e <;> rw [e] <;> assumption
        exact (same i k h hk).trans z
  have inj : Function.Injective ((ev a).prod (ev b)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact zero x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  have two : finrank ℝ S ≤ 2 := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  refine ⟨pos,two,?_⟩
  intro hu
  have inj' : Function.Injective (ev k) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have gu : ev u x = 0 := x.property.2.1
    exact zero x (by grind) (by grind)
  have one : finrank ℝ S ≤ 1 := by simpa using LinearMap.finrank_le_finrank_of_injective inj'
  exact le_antisymm one pos
#print axioms new_count
#print axioms old_count
end
end Revision.Network
