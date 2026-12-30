import Revision.FrameSize

namespace Revision
open Matrix SAC Module
noncomputable section
variable {n r k : ℕ}
local notation "Vec" => Fin n → ℝ
local notation "Rect" => Matrix (Fin r) (Fin k) ℝ
local notation "Sq" => Matrix (Fin r) (Fin r) ℝ

-- Avoid every cancellation on a shared nonzero column simultaneously.
theorem generic_weights (C : Rect) :
    ∃ y : Fin k → ℝ, Positive y ∧ ∀ i j a, C i a ≠ 0 → C j a ≠ 0 →
      (C * diagonal y * Cᵀ) i j ≠ 0 := by
  classical
  let f (u : Fin r × Fin r) : MvPolynomial (Fin k) ℝ :=
    ∑ l, MvPolynomial.C (C u.1 l) * MvPolynomial.X l * MvPolynomial.C (C u.2 l)
  have ev (i j) (y : Fin k → ℝ) :
      MvPolynomial.eval y (f (i,j)) = (C * diagonal y * Cᵀ) i j := by
    simp [f,Matrix.mul_apply,diagonal_apply]
  let edges := Finset.univ.filter fun u => f u ≠ 0
  have nz : (∏ u ∈ edges, f u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ h => (Finset.mem_filter.mp h).2)
  have good : ∃ y, Positive y ∧ MvPolynomial.eval y (∏ u ∈ edges, f u) ≠ 0 := by
    by_contra! h
    apply nz
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite _)
    intro y hy
    rw [map_zero]
    exact h y (fun i => hy i (Set.mem_univ _))
  obtain ⟨y,hy,hn⟩ := good
  rw [map_prod] at hn
  refine ⟨y,hy,?_⟩
  intro i j a hi hj
  rw [← ev]
  apply Finset.prod_ne_zero_iff.mp hn
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro zero
  have h := ev i j (Pi.single a 1)
  rw [zero,map_zero] at h
  simp [Matrix.mul_apply,diagonal_apply,Pi.single_apply,hi,hj] at h

theorem connected_freeze (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect)
    (hc : ∀ i j, Relation.ReflTransGen (fun u v => incidence e C v u ≠ 0) i j) :
    ∃ y : Fin k → ℝ, Positive y ∧
      ∀ i j, Relation.ReflTransGen (fun u v => (C * diagonal y * Cᵀ) v u ≠ 0) i j := by
  obtain ⟨y,hy,gen⟩ := generic_weights C
  refine ⟨y,hy,?_⟩
  intro i j
  let reach := Relation.ReflTransGen (fun u v => (C * diagonal y * Cᵀ) v u ≠ 0) i
  let good : Fin r ⊕ Fin k → Prop := Sum.elim reach (fun a => ∃ u, reach u ∧ C u a ≠ 0)
  have step (s t : Fin r ⊕ Fin k) (h : (fromBlocks 0 C Cᵀ 0) t s ≠ 0) (hs : good s) :
      good t := by
    cases s with
    | inl u =>
      cases t with
      | inl => exact False.elim (h rfl)
      | inr a => exact ⟨u,hs,h⟩
    | inr a =>
      cases t with
      | inr => exact False.elim (h rfl)
      | inl v =>
        obtain ⟨u,hu,hua⟩ := hs
        exact Relation.ReflTransGen.tail hu (gen v u a h hua)
  have all (t : Fin n) : good (e t) := by
    have path := hc (e.symm (.inl i)) t
    induction path with
    | refl =>
      rw [Equiv.apply_symm_apply]
      exact Relation.ReflTransGen.refl
    | tail _ h ih => exact step _ _ h ih
  have last := all (e.symm (.inl j))
  rw [Equiv.apply_symm_apply] at last
  exact last

#print axioms generic_weights
#print axioms connected_freeze

theorem trace_adj_positive (B X : Sq) (hb : B.PosSemidef) (ne : B ≠ 0) (hx : X.PosDef) :
    0 < (B * X.adjugate).trace := by
  obtain ⟨R,hr⟩ := psd_gram_rank B hb
  have sym : X.IsSymm := by
    simpa [IsSymm,IsHermitian,conjTranspose_eq_transpose_of_trivial] using hx.isHermitian
  let w : compression R := ⟨R * X.adjugate,_,by rw [IsSymm,adjugate_transpose,sym.eq],rfl⟩
  have m : w.val * X = X.det • R := by
    change R * X.adjugate * X = _
    rw [Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  have wn : w ≠ 0 := by
    intro e
    rw [e] at m
    change (0 : Matrix (Fin B.rank) (Fin r) ℝ) * X = _ at m
    rw [Matrix.zero_mul] at m
    have hz := (smul_eq_zero.mp m.symm).resolve_left hx.det_pos.ne'
    apply ne
    simpa only [hz,Matrix.zero_mul,Matrix.mul_zero] using hr
  have pd := compressed_pd R X hx
  have lt := lt_of_le_of_ne (pd.2.1 w) (fun h => wn (pd.2.2 w h.symm))
  have id : compressed R X w w = X.det * (B * X.adjugate).trace := by
    have he : (B * X.adjugate).trace = border R w := by
      change _ = (Rᵀ * (R * X.adjugate)).trace
      rw [← Matrix.mul_assoc,← hr]
    rw [he,compressed_eval,border_eval,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [dotProduct_mulVec,← Matrix.mul_apply_eq_vecMul,m]
    change (X.det • R j) ⬝ᵥ w.val j = _
    rw [smul_dotProduct,smul_eq_mul]
  rw [id] at lt
  exact pos_of_mul_pos_right lt hx.det_pos.le

-- All old variables move, including those outside the chosen basis.
-- The multiplier here is a function of the old variables on the positive orthant.
theorem frame_minimum (e : Fin n ≃ Fin r ⊕ Fin k) (C : Rect) (B : Sq)
    (hc : ∀ i j, Relation.ReflTransGen (fun u v => incidence e C v u ≠ 0) i j)
    (hb : B.PosSemidef) (ne : B ≠ 0) (i₀ : Fin r) (z₀ : Vec) (hz : Positive z₀) :
    IsLeast {d : ℕ | Nonempty (ConfigPencil e C B z₀ d)} (r*B.rank - B.rank.choose 2) ∧
    ∀ P : ConfigPencil e C B z₀ (r*B.rank - B.rank.choose 2),
      ∀ m (Q : ConfigPencil e C B z₀ m),
      ∃ T : (Fin (r*B.rank - B.rank.choose 2) → ℝ) →ₗ[ℝ] (Fin m → ℝ),
        Function.Injective T ∧ (∀ v w, v ⬝ᵥ w = T v ⬝ᵥ T w) ∧
        (∀ z, Positive z → ∀ v w, v ⬝ᵥ P.N z *ᵥ w = T v ⬝ᵥ Q.N z *ᵥ T w) ∧
        (∀ v w, v ⬝ᵥ P.D *ᵥ w = T v ⬝ᵥ Q.D *ᵥ T w) ∧
        (r*B.rank - B.rank.choose 2 = m → Function.Surjective T) := by
  obtain ⟨y,hy,conn⟩ := connected_freeze e C hc
  have lower : ∀ d, Nonempty (ConfigPencil e C B z₀ d) → r*B.rank - B.rank.choose 2 ≤ d := by
    rintro d ⟨P⟩
    exact frame_lower e C B hb i₀ y hy conn P
  have hh := trace_adj_positive B _ hb ne (frame_pd e C z₀ hz)
  exact ⟨⟨frame_sharp e C B hb z₀ hz hh,fun {a} h => lower a h⟩,
    fun P _ Q => frame_compression e C B hc hb P lower Q⟩

#print axioms trace_adj_positive
#print axioms frame_minimum
end
end Revision
