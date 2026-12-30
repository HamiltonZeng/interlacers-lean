import Revision.Systems
import Revision.Lower

namespace Revision
open Matrix SAC Module
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "Point" => {z : Fin n → ℝ // Positive z}

abbrev Response (A B : Mat) :=
  Solution (fun z => (dMat A z).det) (fun z => (B * (dMat A z).adjugate).trace)

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {A B : Matrix (Fin n) (Fin n) ℝ}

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
  apply kernel_from_slopes R S _ t z w
  intro i a b
  rw [Response.polar R ha hc hb i a b, Response.polar S ha hc hb i a b]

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
  have gen : Submodule.span ℝ (Set.range fun z : Point => R.x z.val) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (sharp.symm ▸
      realization_span A B ha hc hb i₀ R.N R.D R.slope R.fac R.b R.x R.pd R.sol R.val)
  exact embed_of_kernel R S (same_kernel R S ha hc hb) gen

#print axioms same_kernel
#print axioms response_embedding
end Revision
