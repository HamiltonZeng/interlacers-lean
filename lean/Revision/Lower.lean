import Revision.Span
import Revision.Size

namespace Revision
open Matrix SAC Module
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

-- A single connected diagonal slice suffices for the order bound.
theorem realization_span (A B : Mat) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (i₀ : Fin n)
    (N : (Fin n → ℝ) → Form E)
    (D : Fin n → Form E) (slope : ∀ z, Positive z → ∀ i t,
      N (Function.update z i t) = N (Function.update z i 0) + t • D i)
    (fac : ∀ i, ∃ m : ℕ, ∃ L : Fin m → E →ₗ[ℝ] ℝ,
      ∀ v w, D i v w = ∑ j, L j v * L j w)
    (b : E →ₗ[ℝ] ℝ) (x : (Fin n → ℝ) → E)
    (pd : ∀ z, Positive z → Definite (N z))
    (sol : ∀ z, Positive z → ∀ w, N z (x z) w = (dMat A z).det * b w)
    (val : ∀ z, Positive z → b (x z) = (B * (dMat A z).adjugate).trace) :
    n*B.rank - B.rank.choose 2 ≤ finrank ℝ
      (Submodule.span ℝ (Set.range fun z : {z // Positive z} => x z.val)) := by
  have hn : Separate N :=
    fun z hz i => ⟨N (Function.update z i 0), D i, fun t _ => slope z hz i t⟩
  have ht (i : Fin n) : ∃ T : E →ₗ[ℝ] (Fin n → ℝ), ∀ z, Positive z →
      T (x z) = B *ᵥ col A i z := by
    obtain ⟨m,L,hl⟩ := fac i
    exact (slice_kernel A B ha hc hb i N hn (D i) (fun z hz => slope z hz i)
      L hl b x pd sol val).2.2
  choose T he using ht
  let F : E →ₗ[ℝ] Mat :=
    { toFun := fun v => Matrix.of (fun j i => T i v j)
      map_add' := by intro a b; ext; simp
      map_smul' := by intro c a; ext; simp }
  let mulB : Mat →ₗ[ℝ] Mat :=
    { toFun := fun M => B * M
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := by intro c m; simp }
  let S := Submodule.span ℝ (Set.range fun z : {z // Positive z} => x z.val)
  apply matrix_lower B (F.comp S.subtype)
  intro u
  apply rank_one_mem A ha hc i₀ ((LinearMap.range (F.comp S.subtype)).comap mulB) _ u
  intro z hz
  have hx : x z ∈ S := Submodule.subset_span ⟨⟨z,hz⟩,rfl⟩
  refine ⟨⟨x z,hx⟩, ?_⟩
  ext j i
  change T i (x z) j = (B * (dMat A z).adjugate) j i
  rw [he i z hz]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, col, eval_cofV]

#print axioms realization_span
theorem realization_lower (A B : Mat) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (i₀ : Fin n)
    (N : (Fin n → ℝ) → Form E)
    (D : Fin n → Form E) (slope : ∀ z, Positive z → ∀ i t,
      N (Function.update z i t) = N (Function.update z i 0) + t • D i)
    (fac : ∀ i, ∃ m : ℕ, ∃ L : Fin m → E →ₗ[ℝ] ℝ,
      ∀ v w, D i v w = ∑ j, L j v * L j w)
    (b : E →ₗ[ℝ] ℝ) (x : (Fin n → ℝ) → E)
    (pd : ∀ z, Positive z → Definite (N z))
    (sol : ∀ z, Positive z → ∀ w, N z (x z) w = (dMat A z).det * b w)
    (val : ∀ z, Positive z → b (x z) = (B * (dMat A z).adjugate).trace) :
    n*B.rank - B.rank.choose 2 ≤ finrank ℝ E :=
  (realization_span A B ha hc hb i₀ N D slope fac b x pd sol val).trans (Submodule.finrank_le _)
#print axioms realization_lower
end Revision
