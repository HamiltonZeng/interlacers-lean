import Revision.Comparison
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace Revision
open Matrix SAC
variable {n d : ℕ}
local notation "Sq" => Matrix (Fin d) (Fin d) ℝ

theorem rank_one_slope (D : Sq) (hd : D.PosSemidef)
    (c : ℝ) (hc : 0 < c) (aff : ∀ t : ℝ, (1 + t • D).det = 1 + t*c) :
    D.rank = 1 := by
  let H := hd.isHermitian
  let l := H.eigenvalues
  have spec (t : ℝ) : (∏ i, (1+t*l i)) = 1+t*c := by
    rw [← aff]
    have e : 1 + t • D = Unitary.conjStarAlgAut ℝ _ H.eigenvectorUnitary
        (1 + t • diagonal l) := by
      rw [map_add, map_one, map_smul]
      have eq : D = Unitary.conjStarAlgAut ℝ _ H.eigenvectorUnitary (diagonal l) := by
        simpa [l] using H.spectral_theorem
      rw [← eq]
    rw [e, Unitary.conjStarAlgAut_apply, Matrix.det_mul_comm, ← Matrix.mul_assoc]
    rw [Unitary.coe_star_mul_self, Matrix.one_mul]
    have diag : (1 : Sq) + t • diagonal l = diagonal (fun i => 1+t*l i) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [diag, det_diagonal]
  have root : (∏ i, (1+ (-1/c)*l i)) = 0 := by
    rw [spec]
    field_simp
    ring
  obtain ⟨i,hi,he⟩ := Finset.prod_eq_zero_iff.mp root
  have li : l i = c := by
    field_simp at he
    linarith
  have rest : (∏ j ∈ Finset.univ.erase i, (1 + l j)) = 1 := by
    have a := spec 1
    simp only [one_mul] at a
    rw [← Finset.mul_prod_erase _ _ hi, li] at a
    exact mul_left_cancel₀ (by linarith : (1:ℝ)+c ≠ 0) (a.trans (mul_one _).symm)
  have other (j) (hne : j ≠ i) : l j = 0 := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hprod : 1 ≤ ∏ k ∈ (Finset.univ.erase i).erase j, (1 + l k) :=
      Finset.one_le_prod₀ fun k _ => le_add_of_nonneg_right (hd.eigenvalues_nonneg k)
    rw [← Finset.mul_prod_erase _ _ hj] at rest
    have hj0 : 0 ≤ l j := hd.eigenvalues_nonneg j
    nlinarith
  rw [H.rank_eq_card_non_zero_eigs, Fintype.card_eq_one_iff]
  refine ⟨⟨i, by change l i ≠ 0; rw [li]; exact hc.ne'⟩, ?_⟩
  intro j
  apply Subtype.ext
  exact by_contra fun h => j.property (other j.val h)

#print axioms rank_one_slope
private theorem factor_slope (D : Sq) (hd : D.PosSemidef) (hr : D.rank = 1) :
    ∃ b : Fin d → ℝ, b ≠ 0 ∧ D = vecMulVec b b := by
  obtain ⟨R,hR⟩ := psd_gram_rank D hd
  let i : Fin D.rank := ⟨0, by omega⟩
  have eq : D = vecMulVec (R i) (R i) := by
    ext j k
    conv => lhs; rw [hR, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rfl
    · intro l _ hl
      exact (hl (Fin.ext (by omega))).elim
    · simp
  refine ⟨R i, ?_, eq⟩
  intro he
  rw [he] at eq
  have dz : D = 0 := by simpa using eq
  rw [dz, Matrix.rank_zero] at hr
  contradiction

theorem scalar_from_det (N : Sq) (hn : N.PosDef) (b : Fin d → ℝ) (hb : b ≠ 0)
    (p h q : ℝ) (det : ∀ t : ℝ, (N + t • vecMulVec b b).det = q*(p+t*h)) :
    b ⬝ᵥ (p • (N⁻¹ *ᵥ b)) = h := by
  let y := N⁻¹ *ᵥ b
  have ny : N *ᵥ y = b := by
    unfold y
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det N).mp hn.isUnit),
      one_mulVec]
  let c := b ⬝ᵥ y
  have hc : 0 < c := by simpa [c,y] using hn.inv.dotProduct_mulVec_pos hb
  have hy : y ≠ 0 := by intro he; rw [he, mulVec_zero] at ny; exact hb ny.symm
  have z : (N + (-1/c) • vecMulVec b b).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨y, hy, ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, ny, vecMulVec_mulVec, op_smul_eq_smul]
    change b + (-1/c) • (c • b) = 0
    rw [smul_smul, div_mul_cancel₀ _ hc.ne', neg_one_smul, add_neg_cancel]
  have qne : q ≠ 0 := by
    intro he
    have hh := det 0
    simp [he] at hh
    exact hn.det_pos.ne' hh
  rw [det] at z
  have e := (mul_eq_zero.mp z).resolve_left qne
  field_simp at e
  rw [dotProduct_smul, smul_eq_mul]
  change p*c = h
  linarith

#print axioms scalar_from_det
private theorem definite_form (N : Sq) (hn : N.PosDef) : Definite (Matrix.toBilin' N) := by
  have sym : N.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hn.isHermitian
  simp only [Definite, Matrix.toBilin'_apply']
  refine ⟨fun v w => sym.dotProduct_mulVec_comm, ?_, ?_⟩
  · intro v
    simpa using hn.posSemidef.dotProduct_mulVec_nonneg v
  · intro v hv
    by_contra ne
    have pos : 0 < v ⬝ᵥ N *ᵥ v := by simpa using hn.dotProduct_mulVec_pos ne
    exact pos.ne' hv

private theorem gram_rows (D : Sq) (hd : D.PosSemidef) :
    ∃ m : ℕ, ∃ L : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ,
      ∀ v w, Matrix.toBilin' D v w = ∑ j, L j v * L j w := by
  obtain ⟨R,hr⟩ := psd_gram_rank D hd
  refine ⟨D.rank, fun j => (LinearMap.proj j).comp (Matrix.mulVecLin R), ?_⟩
  intro v w
  rw [Matrix.toBilin'_apply']
  conv => lhs; rw [hr, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

structure Pencil (p h : (Fin n → ℝ) → ℝ) (z₀ : Fin n → ℝ)
    (d : ℕ) where
  N : (Fin n → ℝ) → Matrix (Fin d) (Fin d) ℝ
  W : Fin n → Matrix (Fin d) (Fin d) ℝ
  D : Matrix (Fin d) (Fin d) ℝ
  q : (Fin n → ℝ) → ℝ
  pd : ∀ z, Positive z → (N z).PosDef
  hw : ∀ i, (W i).PosSemidef
  hd : D.PosSemidef
  slope : ∀ z, Positive z → ∀ i (t : ℝ),
    N (Function.update z i t) = N (Function.update z i 0) + t • W i
  det : ∀ z, Positive z → ∀ t : ℝ, (N z + t • D).det =
    q z * (p z + t*h z)
  hz : Positive z₀
  norm : N z₀ = 1
  pos : 0 < q z₀ * h z₀

theorem Pencil.response {p h : (Fin n → ℝ) → ℝ} {z₀ : Fin n → ℝ}
    (P : Pencil p h z₀ d) :
    ∃ R : Solution p h (Fin d → ℝ),
      (∀ z, R.N z = Matrix.toBilin' (P.N z)) ∧
      (∀ v w, v ⬝ᵥ P.D *ᵥ w = R.b v * R.b w) := by
  obtain ⟨N,W,D,q,pd,hw,hd,slope,det,hz,norm,pos⟩ := P
  dsimp only
  have at0 := det z₀ hz 0
  simp [norm] at at0
  have hr : D.rank = 1 := by
    apply rank_one_slope D hd _ pos
    intro t
    have e := det z₀ hz t
    rw [norm] at e
    rw [e, mul_add, ← at0]
    ring
  obtain ⟨b,ne,rfl⟩ := factor_slope D hd hr
  let l : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => b ⬝ᵥ v
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  let x := fun z => p z • ((N z)⁻¹ *ᵥ b)
  let R : Solution p h (Fin d → ℝ) := Solution.mk (fun z => Matrix.toBilin' (N z))
    (fun i => Matrix.toBilin' (W i))
    (fun z h i t => by rw [slope z h, map_add, map_smul])
    (fun i => gram_rows _ (hw i)) l x (fun z h => definite_form _ (pd z h))
    (by
      intro z h w
      rw [(definite_form _ (pd z h)).1, Matrix.toBilin'_apply']
      unfold x
      rw [Matrix.mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((isUnit_iff_isUnit_det _).mp (pd z h).isUnit), one_mulVec, dotProduct_smul,
        smul_eq_mul, dotProduct_comm]
      rfl)
    (fun z h => scalar_from_det _ (pd z h) b ne _ _ _ (det z h))
  refine ⟨R,fun _ => rfl,?_⟩
  intro v w
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v b, mul_comm]
  rfl

abbrev Admissible (A B : Matrix (Fin n) (Fin n) ℝ) :=
  Pencil (fun z => (dMat A z).det) (fun z => (B * (dMat A z).adjugate).trace)

-- Normalized diagonal slice. The multiplier is an arbitrary function of
-- the old variables, with no degree or sign assumption.
theorem determinant_lower (A B : Matrix (Fin n) (Fin n) ℝ) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (i₀ : Fin n)
    (N : (Fin n → ℝ) → Sq) (W : Fin n → Sq) (D : Sq)
    (pd : ∀ z, Positive z → (N z).PosDef)
    (hw : ∀ i, (W i).PosSemidef) (hd : D.PosSemidef)
    (slope : ∀ z, Positive z → ∀ i (t : ℝ),
      N (Function.update z i t) = N (Function.update z i 0) + t • W i)
    (q : (Fin n → ℝ) → ℝ)
    (det : ∀ z, Positive z → ∀ t : ℝ, (N z + t • D).det =
      q z * ((dMat A z).det + t*(B * (dMat A z).adjugate).trace))
    (z₀ : Fin n → ℝ) (hz : Positive z₀) (norm : N z₀ = 1)
    (pos : 0 < q z₀ * (B * (dMat A z₀).adjugate).trace) :
    n*B.rank - B.rank.choose 2 ≤ d := by
  let P : Admissible A B z₀ d := ⟨N,W,D,q,pd,hw,hd,slope,det,hz,norm,pos⟩
  obtain ⟨R,_,_⟩ := P.response
  simpa using realization_lower A B ha hc hb i₀ R.N R.D R.slope R.fac R.b R.x R.pd R.sol R.val

theorem determinant_embedding {d' : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {z₀ : Fin n → ℝ} (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (i₀ : Fin n)
    (P : Admissible A B z₀ d) (Q : Admissible A B z₀ d')
    (sharp : d = n*B.rank - B.rank.choose 2) :
    ∃ T : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ), Function.Injective T ∧
      (∀ v w, v ⬝ᵥ w = T v ⬝ᵥ T w) ∧
      (∀ z, Positive z → ∀ v w, v ⬝ᵥ P.N z *ᵥ w = T v ⬝ᵥ Q.N z *ᵥ T w) ∧
      (∀ v w, v ⬝ᵥ P.D *ᵥ w = T v ⬝ᵥ Q.D *ᵥ T w) ∧
      (d = d' → Function.Surjective T) := by
  obtain ⟨R,hR,bR⟩ := P.response
  obtain ⟨S,hS,bS⟩ := Q.response
  obtain ⟨T,inj,_,eq,lin,surj⟩ := response_embedding R S ha hc hb i₀ (by simpa using sharp)
  simp only [hR,hS,Matrix.toBilin'_apply'] at eq
  refine ⟨T,inj,?_,eq,?_,fun h => surj (by simp [h])⟩
  · simpa only [P.norm,Q.norm,one_mulVec] using eq z₀ P.hz
  · intro v w
    rw [bR,bS,lin,lin]

#print axioms Pencil.response
#print axioms determinant_lower
#print axioms determinant_embedding
end Revision
