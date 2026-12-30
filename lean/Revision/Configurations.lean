import Revision.SchurLift

namespace Revision
open Matrix SAC
noncomputable section
variable {n r k d m : ℕ}
local notation "Vec" => Fin n → ℝ
local notation "Rect" => Matrix (Fin r) (Fin k) ℝ
local notation "Sq" => Matrix (Fin r) (Fin r) ℝ

def rowsPart (e : Fin n ≃ Fin r ⊕ Fin k) (z : Vec) := fun i => z (e.symm (.inl i))
def colsPart (e : Fin n ≃ Fin r ⊕ Fin k) (z : Vec) := fun i => z (e.symm (.inr i))
def frame (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (z : Vec) :=
  config C (rowsPart e z) (colsPart e z)
def incidence (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) :=
  (fromBlocks 0 C Cᵀ 0).submatrix e e
def outside (e : Fin n ≃ Fin r ⊕ Fin k) :=
  Finset.univ.filter fun i => (e i).isRight

theorem incidence_symm (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) : (incidence e C).IsSymm := by
  ext i j
  simp only [incidence,transpose_apply,submatrix_apply]
  cases e i <;> cases e j <;> rfl

theorem pad_psd (e : Fin n ≃ Fin r ⊕ Fin k) (B : Sq) (hb : B.PosSemidef) :
    ((padded B k).submatrix e e).PosSemidef := by
  have ps : (padded B k).PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial]
      have b : Bᵀ = B := by simpa [IsHermitian,conjTranspose_eq_transpose_of_trivial] using hb.isHermitian
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg (fun M => M i j) b
        | inr => rfl
      | inr => cases j <;> rfl
    · intro x
      simpa [padded,dotProduct,mulVec,Fintype.sum_sum_type] using
        hb.dotProduct_mulVec_nonneg (fun i => x (.inl i))
  exact ps.submatrix e

def common (e : Fin n ≃ Fin r ⊕ Fin k) (z : Vec) :=
  weight (outside e) z * (auxBlock (colsPart e z)).det

theorem frame_identity (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (B : Sq) (z : Vec) (hz : Positive z) :
    common e z ≠ 0 ∧
    turn (outside e) (baseP (incidence e C)) z = common e z * (frame e C z).det ∧
    turn (outside e) (baseH (incidence e C) ((padded B k).submatrix e e)) z =
      common e z * (B * (frame e C z).adjugate).trace := by
  let H := fromBlocks (diagonal (rowsPart e z)) (-C) (-Cᵀ) (auxBlock (colsPart e z))
  have eq : dMat (incidence e C) (signCoords (outside e) (invCoords (outside e) z)) =
      H.submatrix e e := by
    ext i j
    obtain ⟨a,rfl⟩ := e.symm.surjective i
    obtain ⟨b,rfl⟩ := e.symm.surjective j
    cases a <;> cases b <;>
      simp [dMat,diagonal_apply,H,incidence,outside,signCoords,invCoords,rowsPart,colsPart,auxBlock]
  have tr (Y : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℝ) :
      (Y.submatrix e e).trace = Y.trace := Equiv.sum_comp e (fun j => Y j j)
  obtain ⟨ne,hp,hh⟩ := block_identity C B (rowsPart e z) (colsPart e z) (fun i => hz _)
  refine ⟨mul_ne_zero (weight_pos (outside e) hz).ne' ne, ?_,?_⟩
  · rw [turn,baseP,eq,det_submatrix_equiv_self,common,mul_assoc]
    exact congrArg _ hp
  · rw [turn,baseH,eq,adjugate_submatrix_equiv_self,submatrix_mul_equiv,tr,common,mul_assoc]
    exact congrArg _ hh

#print axioms frame_identity

variable {p h p' h' c : (Fin n → ℝ) → ℝ} {z₀ : Fin n → ℝ}

def Pencil.rescale (P : Pencil p h z₀ d)
    (eq : ∀ z, Positive z → c z ≠ 0 ∧ p' z = c z * p z ∧ h' z = c z * h z) :
    Pencil p' h' z₀ d where
  N := P.N
  W := P.W
  D := P.D
  q := fun z => P.q z / c z
  pd := P.pd
  hw := P.hw
  hd := P.hd
  slope := P.slope
  det := by
    intro z hz t
    obtain ⟨ne,a,b⟩ := eq _ hz
    rw [P.det z hz t,a,b]
    field_simp
  hz := P.hz
  norm := P.norm
  pos := by
    obtain ⟨ne,_,b⟩ := eq _ P.hz
    rw [b,← mul_assoc,div_mul_cancel₀ _ ne]
    exact P.pos

theorem scale_back (eq : ∀ z, Positive z → c z ≠ 0 ∧ p' z = c z * p z ∧ h' z = c z * h z) :
    ∀ z, Positive z → (c z)⁻¹ ≠ 0 ∧ p z = (c z)⁻¹ * p' z ∧ h z = (c z)⁻¹ * h' z := by
  intro z hz
  obtain ⟨ne,a,b⟩ := eq z hz
  rw [a,b,inv_mul_cancel_left₀ ne,inv_mul_cancel_left₀ ne]
  exact ⟨inv_ne_zero ne,rfl,rfl⟩

abbrev ConfigPencil (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (B : Sq) :=
  Pencil (fun z => (frame e C z).det) (fun z => (B * (frame e C z).adjugate).trace)

theorem frame_compression (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (B : Sq)
    (hc : ∀ i j, Relation.ReflTransGen (fun u v => incidence e C v u ≠ 0) i j)
    (hb : B.PosSemidef) (P : ConfigPencil e C B z₀ d)
    (minimal : ∀ a, Nonempty (ConfigPencil e C B z₀ a) → d ≤ a)
    (Q : ConfigPencil e C B z₀ m) :
    ∃ T : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ), Function.Injective T ∧
      (∀ v w, v ⬝ᵥ w = T v ⬝ᵥ T w) ∧
      (∀ z, Positive z → ∀ v w, v ⬝ᵥ P.N z *ᵥ w = T v ⬝ᵥ Q.N z *ᵥ T w) ∧
      (∀ v w, v ⬝ᵥ P.D *ᵥ w = T v ⬝ᵥ Q.D *ᵥ T w) ∧
      (d = m → Function.Surjective T) := by
  have eq := frame_identity e C B
  refine reciprocal_compression _ _ (incidence_symm e C) hc (pad_psd e B hb) (outside e)
    (P.rescale eq) ?_ (Q.rescale eq)
  rintro a ⟨H⟩
  exact minimal a ⟨H.rescale (c := fun z => (common e z)⁻¹) (scale_back eq)⟩

#print axioms frame_compression
end
end Revision
