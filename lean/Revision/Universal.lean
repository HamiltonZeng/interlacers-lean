import Revision.Attainment
import Revision.Switched

namespace Revision
open Matrix SAC Module
noncomputable section
variable {n d m : ℕ}
local notation "Point" => {z : Fin n → ℝ // Positive z}
variable {p h : (Fin n → ℝ) → ℝ} {z₀ : Fin n → ℝ}
variable {E : Type} [AddCommGroup E] [Module ℝ E]

-- Restricting to the span of the responses preserves their scalar equations.
theorem restrict_solution (R : Solution p h E) (U : Submodule ℝ E)
    (hu : ∀ z, Positive z → R.x z ∈ U) : Nonempty (Solution p h U) := by
  classical
  let x := fun z => if hz : Positive z then (⟨R.x z,hu z hz⟩ : U) else 0
  have hx (z) (hz : Positive z) : U.subtype (x z) = R.x z := by simp [x,hz]
  let pull := fun M : Form E => M.compl₁₂ U.subtype U.subtype
  refine ⟨⟨fun z => pull (R.N z),fun i => pull (R.D i),?_,?_,R.b.comp U.subtype,x,?_,?_,?_⟩⟩
  · intro z hz i t
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    rw [R.slope z hz]
    rfl
  · intro i
    obtain ⟨k,L,eq⟩ := R.fac i
    exact ⟨k,fun j => (L j).comp U.subtype,fun a b => eq _ _⟩
  · intro z hz
    obtain ⟨sym,nn,pos⟩ := R.pd z hz
    exact ⟨fun a b => sym _ _,fun a => nn _,fun a e => Subtype.ext (pos _ e)⟩
  · intro z hz w
    change R.N z (U.subtype (x z)) w.val = p z * R.b w.val
    rw [hx _ hz,R.sol _ hz]
  · intro z hz
    rw [LinearMap.comp_apply,hx _ hz,R.val _ hz]

theorem minimal_span (P : Pencil p h z₀ d)
    (minimal : ∀ k, Nonempty (Pencil p h z₀ k) → d ≤ k)
    (R : Solution p h (Fin d → ℝ)) :
    Submodule.span ℝ (Set.range fun z : Point => R.x z.val) = ⊤ := by
  let U := Submodule.span ℝ (Set.range fun z : Point => R.x z.val)
  obtain ⟨T⟩ := restrict_solution R U
    (fun z hz => Submodule.subset_span (Set.mem_range_self (⟨z,hz⟩ : Point)))
  have nz (z) (hpos : Positive z) : p z ≠ 0 := by
    have det := P.det z hpos 0
    simp at det
    intro e
    rw [e,mul_zero] at det
    exact (P.pd _ hpos).det_pos.ne' det
  have val : 0 < h z₀ / p z₀ := by
    have e := P.det z₀ P.hz 0
    simp [P.norm] at e
    have eq : h z₀ / p z₀ = P.q z₀ * h z₀ := by
      apply (div_eq_iff (nz _ P.hz)).mpr
      rw [mul_right_comm,← e,one_mul]
    rw [eq]
    exact P.pos
  have le := minimal (finrank ℝ U) (solution_pencil T z₀ P.hz nz val rfl)
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U) (by simpa using le))

-- One isometry for all old variables, without freezing any of them.
-- The hypothesis of minimum order is only within the indicated class.
theorem reciprocal_compression (A B : Matrix (Fin n) (Fin n) ℝ)
    (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (S : Finset (Fin n))
    (P : Pencil (turn S (baseP A)) (turn S (baseH A B)) z₀ d)
    (minimal : ∀ k, Nonempty (Pencil (turn S (baseP A)) (turn S (baseH A B)) z₀ k) → d ≤ k)
    (Q : Pencil (turn S (baseP A)) (turn S (baseH A B)) z₀ m) :
    ∃ T : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ), Function.Injective T ∧
      (∀ v w, v ⬝ᵥ w = T v ⬝ᵥ T w) ∧
      (∀ z, Positive z → ∀ v w, v ⬝ᵥ P.N z *ᵥ w = T v ⬝ᵥ Q.N z *ᵥ T w) ∧
      (∀ v w, v ⬝ᵥ P.D *ᵥ w = T v ⬝ᵥ Q.D *ᵥ T w) ∧
      (d = m → Function.Surjective T) := by
  obtain ⟨R,hR,bR⟩ := P.response
  obtain ⟨V,hV,bV⟩ := Q.response
  have eqn := kernel_from_slopes R V (by
    intro i z w
    rw [Realizes.polar R ha hc hb i _ _ z.property w.property,
      Realizes.polar V ha hc hb i _ _ z.property w.property])
  obtain ⟨T,inj,_,eq,lin,surj⟩ := embed_of_kernel R V eqn (minimal_span P minimal R)
  simp only [hR,hV,Matrix.toBilin'_apply'] at eq
  refine ⟨T,inj,?_,eq,?_,fun e => surj (by simp [e])⟩
  · simpa only [P.norm,Q.norm,one_mulVec] using eq z₀ P.hz
  · intro v w
    rw [bR,bV,lin,lin]

#print axioms restrict_solution
#print axioms minimal_span
#print axioms reciprocal_compression
end
end Revision
