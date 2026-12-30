import Revision.FivePoint
import SAC.Theorem31

namespace Revision
open Matrix SAC MvPolynomial
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

-- Multiaffinity proved directly by interpolating the one varying row.
private theorem row_det (M : ℝ → Mat) (i : Fin n)
    (fix : ∀ t j k, j ≠ i → M t j k = M 0 j k)
    (aff : ∀ t k, M t i k = M 0 i k + t * (M 1 i k - M 0 i k)) (t : ℝ) :
    (M t).det = (M 0).det + t*((M 1).det - (M 0).det) := by
  have eq (s : ℝ) : M s = (M 0).updateRow i ((M 0) i + s • ((M 1) i - (M 0) i)) := by
    ext j k
    by_cases h : j = i
    · subst j
      simpa using aff s k
    · simp [h, fix s j k h]
  have val (s : ℝ) : (M s).det = (M 0).det +
      s * ((M 0).updateRow i ((M 1) i - (M 0) i)).det := by
    conv => lhs; rw [eq s, det_updateRow_add, det_updateRow_smul]
    simp
  rw [val t, val 1]
  ring

def AllLines (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ z i, ∃ p q : ℝ, ∀ t, f (Function.update z i t) = p + t*q

theorem diagonal_lines (A B : Mat) :
    AllLines (fun z => (dMat A z).det) ∧
    AllLines (fun z => (B * (dMat A z).adjugate).trace) := by
  have fix (z : Fin n → ℝ) (i : Fin n) (t : ℝ) (j k : Fin n) (h : j ≠ i) :
      dMat A (Function.update z i t) j k = dMat A (Function.update z i 0) j k := by
    simp [dMat, diagonal_apply, h]
  have aff (z : Fin n → ℝ) (i : Fin n) (t : ℝ) (k : Fin n) :
      dMat A (Function.update z i t) i k = dMat A (Function.update z i 0) i k +
      t*(dMat A (Function.update z i 1) i k - dMat A (Function.update z i 0) i k) := by
    by_cases h : i = k <;> simp [dMat, h]
    ring
  constructor
  · intro z i
    let M := fun t : ℝ => dMat A (Function.update z i t)
    exact ⟨(M 0).det, (M 1).det - (M 0).det, fun t => row_det M i (fix z i) (aff z i) t⟩
  · intro z i
    let M := fun t : ℝ => dMat A (Function.update z i t)
    let h := fun t => (B * (M t).adjugate).trace
    refine ⟨h 0, h 1 - h 0, ?_⟩
    intro t
    have entry (j k : Fin n) :
        (M t).adjugate j k = (M 0).adjugate j k +
          t * ((M 1).adjugate j k - (M 0).adjugate j k) := by
      simp only [adjugate_apply]
      apply row_det (fun s => (M s).updateRow k (Pi.single j 1)) i
      · intro s a b ha
        by_cases e : a = k
        · simp [e]
        · simpa [e, M] using fix z i s a b ha
      · intro s b
        by_cases e : i = k
        · simp [e]
        · simpa [e, M] using aff z i s b
    change h t = h 0 + t * (h 1 - h 0)
    simp only [h, Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [entry]
    ring
theorem diagonal_data (A B : Mat) :
    Separate (fun z => (dMat A z).det) ∧
    Separate (fun z => (B * (dMat A z).adjugate).trace) := by
  have sep (f : (Fin n → ℝ) → ℝ) (h : AllLines f) : Separate f := by
    intro z _ i
    obtain ⟨p,q,e⟩ := h z i
    exact ⟨p,q,fun t _ => e t⟩
  exact ⟨sep _ (diagonal_lines A B).1,sep _ (diagonal_lines A B).2⟩
#print axioms diagonal_data
variable {E : Type} [AddCommGroup E] [Module ℝ E]
noncomputable def col (A : Mat) (i : Fin n) (z : Fin n → ℝ) :=
  fun k => eval z (cofV A i k)

-- On one fixed slice, obtain the two-point kernel directly from the
-- scalar realization equations. The rows L factor the i-th coefficient.
theorem slice_kernel {m : ℕ} (A B : Mat) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (i : Fin n)
    (N : (Fin n → ℝ) → Form E) (hn : Separate N)
    (D : Form E) (slope : ∀ z, Positive z → ∀ t : ℝ,
      N (Function.update z i t) = N (Function.update z i 0) + t • D)
    (L : Fin m → E →ₗ[ℝ] ℝ) (fac : ∀ v w, D v w = ∑ j, L j v * L j w)
    (b : E →ₗ[ℝ] ℝ) (x : (Fin n → ℝ) → E)
    (pd : ∀ z, Positive z → Definite (N z))
    (sol : ∀ z, Positive z → ∀ w, N z (x z) w = (dMat A z).det * b w)
    (val : ∀ z, Positive z → b (x z) = (B * (dMat A z).adjugate).trace) :
    B.rank ≤ m ∧ (∀ z w, Positive z → Positive w →
      D (x z) (x w) = col A i z ⬝ᵥ B *ᵥ col A i w) ∧
      ∃ T : E →ₗ[ℝ] (Fin n → ℝ), ∀ z, Positive z → T (x z) = B *ᵥ col A i z := by
  obtain ⟨hp,hh⟩ := diagonal_data A B
  obtain ⟨_,poly⟩ := polynomial_solution N _ _ b x hn hp hh pd sol val
  choose g hg using fun j => poly (L j)
  have energy (z : Fin n → ℝ) (hz : Positive z) :
      D (x z) (x z) = col A i z ⬝ᵥ B *ᵥ col A i z := by
    obtain ⟨p,q,hp'⟩ := hp z hz i
    obtain ⟨h,k,hh'⟩ := hh z hz i
    dsimp only at hp' hh'
    have pos (t : ℝ) (ht : 0 < t) : Positive (Function.update z i t) := by
      intro j
      by_cases e : j = i
      · simpa [e] using ht
      · simpa [e] using hz j
    have em := mixed_energy (N (Function.update z i 0)) D b p q h k
      (fun t => x (Function.update z i t))
      (fun t ht => by rw [← slope z hz t]; exact pd _ (pos t ht))
      (fun t ht w => by
        rw [← slope z hz t, sol _ (pos t ht), hp' t ht, smul_eq_mul])
      (fun t ht => by rw [val _ (pos t ht), hh' t ht, smul_eq_mul]) (z i) (hz i)
    have sym : (dMat A z).IsSymm := (isSymm_diagonal z).sub ha
    have ray := rayleigh_identity (dMat A z) B sym i
    have shift : dMat A z + Matrix.single i i 1 =
        dMat A (Function.update z i (z i + 1)) := by
      ext j k
      by_cases e : j = i <;> by_cases f : k = i <;>
        simp [dMat, diagonal_apply, Matrix.single_apply, e, f] <;> grind
    have p0 := hp' (z i) (hz i)
    have h0 := hh' (z i) (hz i)
    simp only [Function.update_eq_self, smul_eq_mul] at em p0 h0
    dsimp only at ray
    rw [shift, hp' (z i+1) (by linarith [hz i]), hh' (z i+1) (by linarith [hz i]), p0, h0] at ray
    simp only [smul_eq_mul] at ray
    have ce : col A i z = fun j => (dMat A z).adjugate j i := funext (fun j => eval_cofV A i j z)
    rw [em, ce, ← ray]
    ring
  have hsos (z : Fin n → ℝ) :
      (∑ j, (eval z (g j)) ^ 2) = col A i z ⬝ᵥ B *ᵥ col A i z := by
    let P : MvPolynomial (Fin n) ℝ := ∑ j, (g j)^2
    let Q : MvPolynomial (Fin n) ℝ :=
      ∑ u, cofV A i u * ∑ v, C (B u v) * cofV A i v
    have he (w : Fin n → ℝ) : eval w Q = col A i w ⬝ᵥ B *ᵥ col A i w := by
      simp [Q, col, dotProduct, Matrix.mulVec]
    have eq : P = Q := by
      apply MvPolynomial.funext_set (fun _ => Set.Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite _)
      intro w hw
      have hw' : Positive w := fun j => hw j (Set.mem_univ j)
      rw [he, ← energy w hw', fac]
      simp [P, hg _ w hw', pow_two]
    rw [← he, ← eq]
    simp [P]
  obtain ⟨R, hR, hr, hval⟩ := connected_cof_rigidity A ha hc i B hb g hsos
  refine ⟨hr, ?_, ?_⟩
  swap
  ·
    refine ⟨(Matrix.mulVecLin Rᵀ).comp (LinearMap.pi L), ?_⟩
    intro z hz
    have e : (LinearMap.pi L) (x z) = R *ᵥ col A i z := by
      funext j
      exact (hg j z hz).symm.trans (hval z j)
    rw [LinearMap.comp_apply, e, hR, ← Matrix.mulVec_mulVec]
    rfl
  intro z w hz hw
  rw [fac, hR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hg j z hz, ← hg j w hw, hval, hval]
  rfl

#print axioms slice_kernel
end Revision
