import Revision.Construction
import Revision.Coordinates
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Revision
open Matrix SAC Module
variable {n d : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "Sq" => Matrix (Fin d) (Fin d) ℝ

theorem transfer_det (N : Sq) (b x : Fin d → ℝ) (p h : ℝ) (hp : p ≠ 0)
    (sol : N *ᵥ x = p • b) (val : b ⬝ᵥ x = h) (t : ℝ) :
    (N + t • vecMulVec b b).det = (N.det / p) * (p + t*h) := by
  have eq : N + t • vecMulVec b b =
      N * (1 + vecMulVec ((t/p) • x) b) := by
    rw [Matrix.mul_add,Matrix.mul_one,mul_vecMulVec,mulVec_smul,sol,smul_smul,
      div_mul_cancel₀ _ hp,smul_vecMulVec]
  rw [eq,Matrix.det_mul,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul,smul_eq_mul,val]
  field_simp

theorem linear_coords (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    ∃ b : Fin d → ℝ, ∀ x, b ⬝ᵥ x = l x := by
  refine ⟨fun i => l (Pi.single i 1), ?_⟩
  intro x
  have id : (∑ i : Fin d, x i • Pi.single i (1:ℝ)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← id,map_sum]
  simp [dotProduct,mul_comm]

theorem solution_pencil {p h : (Fin n → ℝ) → ℝ} (R : Solution p h E) (z₀ : Fin n → ℝ)
    (hz : Positive z₀) (hp : ∀ z, Positive z → p z ≠ 0)
    (hh : 0 < h z₀ / p z₀) (dim : finrank ℝ E = d) :
    Nonempty (Pencil p h z₀ d) := by
  obtain ⟨e,he⟩ := normalized_basis (R.N z₀) (R.pd _ hz) dim
  obtain ⟨b,hb⟩ := linear_coords (R.b.comp e.toLinearMap)
  let N := fun z => coord e (R.N z)
  let W := fun i => coord e (R.D i)
  have pd (z) (h : Positive z) : (N z).PosDef := coord_pd e _ (R.pd z h)
  have ps (i) : (W i).PosSemidef := by
    obtain ⟨m,L,hL⟩ := R.fac i
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
      ext j k
      have form (j k : Fin d) :
          W i j k = ∑ u, L u (e (Pi.single j 1)) * L u (e (Pi.single k 1)) := by
        rw [← hL, ← coord_eval, mulVec_single_one, single_one_dotProduct]
        rfl
      rw [transpose_apply,form,form]
      exact Finset.sum_congr rfl (fun u _ => mul_comm _ _)
    · intro v
      unfold W
      rw [star_trivial,coord_eval,hL]
      exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have slope (z) (h : Positive z) (i) (t : ℝ) :
      N (Function.update z i t) = N (Function.update z i 0) + t • W i := by
    ext j k
    have entry (M : Form E) : coord e M j k =
        M (e (Pi.single j 1)) (e (Pi.single k 1)) := by
      rw [← coord_eval, mulVec_single_one, single_one_dotProduct]
      rfl
    unfold N W
    rw [R.slope z h, Matrix.add_apply, Matrix.smul_apply, entry,entry,entry]
    rfl
  have bd : (vecMulVec b b).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star b
  refine ⟨⟨N,W,vecMulVec b b,fun z => (N z).det / p z,pd,ps,bd,slope,
    ?_,hz,he,by rw [div_mul_eq_mul_div,mul_div_assoc]; exact mul_pos (pd z₀ hz).det_pos hh⟩⟩
  intro z h t
  apply transfer_det _ _ (e.symm (R.x z)) _ _ (hp z h)
  · funext i
    let y : Fin d → ℝ := Pi.single i 1
    have eq := coord_eval e (R.N z) y (e.symm (R.x z))
    rw [LinearEquiv.apply_symm_apply, (R.pd z h).1, R.sol z h] at eq
    have by' : b ⬝ᵥ y = R.b (e y) := hb y
    rw [← by'] at eq
    simpa [N,y] using eq
  · rw [hb,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,R.val _ h]

theorem response_to_pencil (A B : Mat) (R : Response A B E) (z₀ : Fin n → ℝ)
    (hz : Positive z₀) (hp : ∀ z, Positive z → 0 < (dMat A z).det)
    (hh : 0 < (B * (dMat A z₀).adjugate).trace) (dim : finrank ℝ E = d) :
    Nonempty (Admissible A B z₀ d) := by
  exact solution_pencil R z₀ hz (fun z h => (hp z h).ne') (div_pos hh (hp _ hz)) dim

theorem sharp_pencil (A B : Mat) (ha : A.IsSymm) (hb : B.PosSemidef)
    (z₀ : Fin n → ℝ) (hz : Positive z₀)
    (pd : ∀ z, Positive z → (dMat A z).PosDef)
    (hh : 0 < (B * (dMat A z₀).adjugate).trace) :
    Nonempty (Admissible A B z₀ (n*B.rank - B.rank.choose 2)) := by
  obtain ⟨R,hR⟩ := psd_gram_rank B hb
  obtain ⟨X⟩ := exists_response A B ha R hR pd
  exact response_to_pencil A B X z₀ hz (fun z h => (pd z h).det_pos) hh (compression_dim R B hR)

#print axioms transfer_det
#print axioms solution_pencil
#print axioms response_to_pencil
#print axioms sharp_pencil
theorem slice_minimum (A B : Mat) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (i₀ : Fin n) (z₀ : Fin n → ℝ) (hz : Positive z₀)
    (pd : ∀ z, Positive z → (dMat A z).PosDef)
    (hh : 0 < (B * (dMat A z₀).adjugate).trace) :
    IsLeast {k : ℕ | Nonempty (Admissible A B z₀ k)} (n*B.rank - B.rank.choose 2) ∧
    ∀ P : Admissible A B z₀ (n*B.rank - B.rank.choose 2),
      ∀ m (Q : Admissible A B z₀ m),
      ∃ T : (Fin (n*B.rank - B.rank.choose 2) → ℝ) →ₗ[ℝ] (Fin m → ℝ),
        Function.Injective T ∧ (∀ v w, v ⬝ᵥ w = T v ⬝ᵥ T w) ∧
        (∀ z, Positive z → ∀ v w, v ⬝ᵥ P.N z *ᵥ w = T v ⬝ᵥ Q.N z *ᵥ T w) ∧
        (∀ v w, v ⬝ᵥ P.D *ᵥ w = T v ⬝ᵥ Q.D *ᵥ T w) ∧
        (n*B.rank - B.rank.choose 2 = m → Function.Surjective T) := by
  refine ⟨⟨sharp_pencil A B ha hb z₀ hz pd hh, ?_⟩,
    fun P _ Q => determinant_embedding ha hc hb i₀ P Q rfl⟩
  rintro k ⟨P⟩
  exact determinant_lower A B ha hc hb i₀ P.N P.W P.D P.pd P.hw P.hd P.slope P.q
    P.det z₀ P.hz P.norm P.pos

#print axioms slice_minimum
end Revision
