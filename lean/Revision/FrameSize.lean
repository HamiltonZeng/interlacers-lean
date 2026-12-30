import Revision.Configurations

namespace Revision
open Matrix SAC Module
noncomputable section
variable {n r k d : ℕ}
local notation "Vec" => Fin n → ℝ
local notation "Rect" => Matrix (Fin r) (Fin k) ℝ
local notation "Sq" => Matrix (Fin r) (Fin r) ℝ

def joinPoint (e : Fin n ≃ Fin r ⊕ Fin k) (z : Fin r → ℝ) (y : Fin k → ℝ) : Vec :=
  fun i => Sum.elim z y (e i)

@[simp] theorem at_join (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (z : Fin r → ℝ) (y : Fin k → ℝ) :
    frame e C (joinPoint e z y) = config C z y := by
  unfold frame
  congr 1 <;> funext i <;> simp [rowsPart,colsPart,joinPoint]

theorem upd_join (e : Fin n ≃ Fin r ⊕ Fin k) (z : Fin r → ℝ) (y : Fin k → ℝ) (i : Fin r) (t : ℝ) :
    joinPoint e (Function.update z i t) y =
      Function.update (joinPoint e z y) (e.symm (.inl i)) t := by
  funext j
  obtain ⟨a,rfl⟩ := e.symm.surjective j
  cases a <;> simp [joinPoint,Function.update_apply]

def slopeVec (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (i : Fin n) : Fin r → ℝ :=
  Sum.elim (fun a => Pi.single a 1) Cᵀ (e i)

theorem sum_frame (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (z : Vec) (i j : Fin r) :
    frame e C z i j = ∑ a, z a * (slopeVec e C a i * slopeVec e C a j) := by
  rw [← Equiv.sum_comp e.symm (fun a => z a * (slopeVec e C a i * slopeVec e C a j)),
    Fintype.sum_sum_type]
  have left (a : Fin r) : slopeVec e C (e.symm (.inl a)) = Pi.single a 1 := by
    unfold slopeVec; rw [Equiv.apply_symm_apply]; rfl
  have right (a : Fin k) : slopeVec e C (e.symm (.inr a)) = Cᵀ a := by
    unfold slopeVec; rw [Equiv.apply_symm_apply]; rfl
  simp only [frame,config,Matrix.add_apply,left,right]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp [diagonal_apply,Pi.single_apply,rowsPart,eq_comm]
    · intro j _ h
      simp [Pi.single_apply,Ne.symm h]
    · simp
  · rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp [colsPart]
    ring

theorem frame_step (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (z : Vec) (a : Fin n) (t : ℝ) :
    frame e C (Function.update z a t) =
      frame e C (Function.update z a 0) + t • vecMulVec (slopeVec e C a) (slopeVec e C a) := by
  ext i j
  rw [Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,sum_frame,sum_frame,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ (fun b => Function.update z a 0 b *
      (slopeVec e C b i * slopeVec e C b j)) (Finset.mem_univ a)]
  simp only [Function.update_self,zero_mul,add_zero,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  simp [(Finset.mem_erase.mp hb).1]

theorem frame_pd (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (z : Vec) (hz : Positive z) :
    (frame e C z).PosDef := by
  have h : (diagonal (colsPart e z)).PosDef := posDef_diagonal_iff.mpr (fun i => hz _)
  apply PosDef.add_posSemidef (posDef_diagonal_iff.mpr (fun i => hz _))
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.posSemidef.mul_mul_conjTranspose_same C

theorem config_symm (C : Rect) (z : Fin r → ℝ) (y : Fin k → ℝ) :
    (config C z y).IsSymm := by
  simp [IsSymm,config,transpose_mul,Matrix.mul_assoc]

#print axioms frame_pd
#print axioms frame_step

theorem frame_sharp (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (B : Sq) (hb : B.PosSemidef)
    (z₀ : Vec) (hz : Positive z₀) (hh : 0 < (B * (frame e C z₀).adjugate).trace) :
    Nonempty (ConfigPencil e C B z₀ (r * B.rank - B.rank.choose 2)) := by
  obtain ⟨R,hr⟩ := psd_gram_rank B hb
  have sym (z) : (frame e C z).adjugate.IsSymm := by
    rw [IsSymm,adjugate_transpose,frame,(config_symm C _ _).eq]
  let x : (Fin n → ℝ) → compression R := fun z =>
    ⟨R * (frame e C z).adjugate,_,sym z,rfl⟩
  have det (z) (h : Positive z) := (frame_pd e C z h).det_pos
  refine solution_pencil (E := compression R) ?_ z₀ hz (fun z h => (det z h).ne')
    (div_pos hh (det z₀ hz)) (compression_dim R B hr)
  refine ⟨fun z => compressed R (frame e C z),
    fun i => compressed R (vecMulVec (slopeVec e C i) (slopeVec e C i)),
    ?_,?_,border R,x,fun z h => compressed_pd R _ (frame_pd e C z h),?_,?_⟩
  · intro z _ i t
    apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro Y
    simp only [frame_step e C z i t,LinearMap.add_apply,LinearMap.smul_apply,compressed_eval,
      Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
      Finset.mul_sum,Finset.sum_add_distrib]
  · intro i
    let u := slopeVec e C i
    let l : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => u ⬝ᵥ v
        map_add' := fun _ _ => dotProduct_add _ _ _
        map_smul' := fun _ _ => dotProduct_smul _ _ _ }
    refine ⟨B.rank,fun j => l.comp (rowMap R j),?_⟩
    intro X Y
    rw [compressed_eval]
    refine Finset.sum_congr rfl ?_
    intro j _
    change X.val j ⬝ᵥ (vecMulVec u u) *ᵥ Y.val j =
      (u ⬝ᵥ X.val j) * (u ⬝ᵥ Y.val j)
    rw [vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,
      dotProduct_comm (X.val j) u,mul_comm]
  · intro z _ w
    rw [compressed_eval,border_eval,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have mul : (x z).val * frame e C z = (frame e C z).det • R := by
      change R * (frame e C z).adjugate * frame e C z = _
      rw [Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
    rw [dotProduct_mulVec,← Matrix.mul_apply_eq_vecMul,mul]
    change ((frame e C z).det • R j) ⬝ᵥ w.val j = _
    rw [smul_dotProduct, smul_eq_mul]
  · intro z _
    change (Rᵀ * (R * (frame e C z).adjugate)).trace = _
    rw [← Matrix.mul_assoc,← hr]

theorem frame_lower {z₀ : Vec} (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (B : Sq)
    (hb : B.PosSemidef) (i₀ : Fin r) (y : Fin k → ℝ) (hy : Positive y)
    (hc : ∀ i j, Relation.ReflTransGen (fun u v => (C * diagonal y * Cᵀ) v u ≠ 0) i j)
    (P : ConfigPencil e C B z₀ d) :
    r * B.rank - B.rank.choose 2 ≤ d := by
  obtain ⟨R,_,_⟩ := P.response
  let A := -(C * diagonal y * Cᵀ)
  have ha : A.IsSymm := by simp [A,IsSymm,transpose_mul,Matrix.mul_assoc]
  have conn : ∀ i j, Relation.ReflTransGen (fun u v => A v u ≠ 0) i j := by
    simpa [A] using hc
  let jn := fun z => joinPoint e z y
  have pos (z) (h : Positive z) : Positive (jn z) := by
    intro i
    unfold jn joinPoint
    cases e i with
    | inl j => exact h j
    | inr j => exact hy j
  have mat (z) : frame e C (jn z) = dMat A z := by simp [jn,dMat,A,config]
  have bound := realization_lower A B ha conn hb i₀ (fun z => R.N (jn z))
    (fun i => R.D (e.symm (.inl i))) (by
      intro z h i t
      unfold jn
      rw [upd_join,upd_join,R.slope _ (pos z h)])
    (fun i => R.fac _) R.b (fun z => R.x (jn z)) (fun z h => R.pd _ (pos z h))
    (fun z h w => by rw [R.sol _ (pos z h),mat])
    (fun z h => by rw [R.val _ (pos z h),mat])
  simpa using bound

#print axioms frame_sharp
#print axioms frame_lower
end
end Revision
