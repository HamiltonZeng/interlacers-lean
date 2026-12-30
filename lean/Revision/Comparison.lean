import Revision.Gram
import Revision.Lower

namespace Revision
open Matrix SAC Module
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "Point" => {z : Fin n → ℝ // Positive z}

structure Response (A B : Mat) (E : Type) [AddCommGroup E] [Module ℝ E] where
  N : (Fin n → ℝ) → Form E
  D : Fin n → Form E
  slope : ∀ z, Positive z → ∀ i t,
    N (Function.update z i t) = N (Function.update z i 0) + t • D i
  fac : ∀ i, ∃ m : ℕ, ∃ L : Fin m → E →ₗ[ℝ] ℝ, ∀ v w, D i v w = ∑ j, L j v * L j w
  b : E →ₗ[ℝ] ℝ
  x : (Fin n → ℝ) → E
  pd : ∀ z, Positive z → Definite (N z)
  sol : ∀ z, Positive z → ∀ w, N z (x z) w = (dMat A z).det * b w
  val : ∀ z, Positive z → b (x z) = (B * (dMat A z).adjugate).trace

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {A B : Matrix (Fin n) (Fin n) ℝ}

private theorem coordinate_constant (f : (Fin n → ℝ) → ℝ)
    (same : ∀ z, Positive z → ∀ i t, 0 < t → f (Function.update z i t) = f z)
    (z w : Point) : f w.val = f z.val := by
  let u := fun S : Finset (Fin n) => fun i => if i ∈ S then w.val i else z.val i
  have hu (S : Finset (Fin n)) : Positive (u S) := by
    intro i
    dsimp [u]
    split
    · exact w.property i
    · exact z.property i
  have eq (S : Finset (Fin n)) : f (u S) = f z.val := by
    induction S using Finset.induction_on with
    | empty => simp [u]
    | insert i S _ ih =>
      have e : u (insert i S) = Function.update (u S) i (w.val i) := by
        funext j
        by_cases h : j = i <;> simp [u,h]
      rw [e,same _ (hu S) i _ (w.property i),ih]
  simpa [u] using eq Finset.univ

theorem Response.polar (R : Response A B E) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (i : Fin n) (z w : Point) :
    R.D i (R.x z.val) (R.x w.val) = col A i z.val ⬝ᵥ B *ᵥ col A i w.val := by
  have hn : Separate R.N :=
    fun t ht j => ⟨R.N (Function.update t j 0), R.D j, fun s _ => R.slope t ht j s⟩
  obtain ⟨_,L,hL⟩ := R.fac i
  exact (slice_kernel A B ha hc hb i R.N hn (R.D i) (fun t ht => R.slope t ht i)
    L hL R.b R.x R.pd R.sol R.val).2.1 _ _ z.property w.property

theorem same_kernel (R : Response A B E) (S : Response A B F) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (t z w : Point) :
    R.N t.val (R.x z.val) (R.x w.val) = S.N t.val (S.x z.val) (S.x w.val) := by
  let f := fun y => R.N y (R.x z.val) (R.x w.val) - S.N y (S.x z.val) (S.x w.val)
  have same (y) (hy : Positive y) (i) (s : ℝ) (_ : 0 < s) :
      f (Function.update y i s) = f y := by
    have changeR := R.slope y hy i (y i)
    have changeS := S.slope y hy i (y i)
    rw [Function.update_eq_self] at changeR changeS
    unfold f
    rw [R.slope y hy i s, S.slope y hy i s, changeR, changeS]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      R.polar ha hc hb i z w, S.polar ha hc hb i z w]
    ring
  apply sub_eq_zero.mp
  change f t.val = 0
  rw [coordinate_constant f same z t]
  unfold f
  rw [R.sol _ z.property, S.sol _ z.property, R.val _ w.property, S.val _ w.property, sub_self]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem response_embedding (R : Response A B E) (S : Response A B F)
    (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (i₀ : Fin n)
    (sharp : finrank ℝ E = n * B.rank - B.rank.choose 2) :
    ∃ T : E →ₗ[ℝ] F, Function.Injective T ∧
      (∀ z, Positive z → T (R.x z) = S.x z) ∧
      (∀ z, Positive z → ∀ v w, R.N z v w = S.N z (T v) (T w)) ∧
      (∀ v, R.b v = S.b (T v)) ∧
      (finrank ℝ E = finrank ℝ F → Function.Surjective T) := by
  let p := fun z : Point => (R.x z.val,S.x z.val)
  let U := Submodule.span ℝ (Set.range p)
  have hp (z) : p z ∈ U := Submodule.subset_span (Set.mem_range_self z)
  let g : Point → U := fun z => ⟨p z,hp z⟩
  have hg : Submodule.span ℝ (Set.range g) = ⊤ := (U.span_range_subtype_eq_top_iff hp).mpr rfl
  let Y := (LinearMap.fst ℝ E F).comp U.subtype
  let a := (LinearMap.snd ℝ E F).comp U.subtype
  have gen : Submodule.span ℝ (Set.range fun z : Point => R.x z.val) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (sharp.symm ▸
      realization_span A B ha hc hb i₀ R.N R.D R.slope R.fac R.b R.x R.pd R.sol R.val)
  have onto : Function.Surjective Y := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact ⟨g z,rfl⟩
  let o : Point := ⟨fun _ => 1, fun _ => zero_lt_one⟩
  obtain ⟨_,T,hinj,ht,forms,surj⟩ := gram_embedding g hg Y a onto
    (fun z : Point => R.N z.val) (fun z : Point => S.N z.val) o
    (R.pd _ o.property).2.2 (S.pd _ o.property).2.2 (same_kernel R S ha hc hb)
  have send (z : Point) : T (R.x z.val) = S.x z.val := ht (g z)
  have linear : R.b = S.b.comp T := by
    apply LinearMap.ext_on_range gen
    intro z
    exact (R.val _ z.property).trans (by rw [LinearMap.comp_apply,send,S.val _ z.property])
  exact ⟨T,hinj,fun z hz => send ⟨z,hz⟩,fun z hz => forms ⟨z,hz⟩,
    fun v => LinearMap.congr_fun linear v,surj⟩

#print axioms same_kernel
#print axioms response_embedding
end Revision
