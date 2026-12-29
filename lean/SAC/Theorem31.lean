module

public import SAC.Connected
public import SAC.RayleighF
public import SAC.ExtraVar

public section

namespace SAC

open Matrix MvPolynomial

noncomputable def IsRayleighSOS {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (g : Fin m → Polynomial (MvPolynomial (Fin n) ℝ)) : Prop :=
  ∀ (t : ℝ) (z : Fin n → ℝ),
    (∑ j, ((Polynomial.map (MvPolynomial.eval z) (g j)).eval t) ^ 2) = rayleighF A B i t z

theorem theorem_3_1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hc : ∀ a b : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) a b)
    (i : Fin n) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef) :
    (∃ g : Fin B.rank → Polynomial (MvPolynomial (Fin n) ℝ), IsRayleighSOS A B i g) ∧
    (∀ (m : ℕ) (g : Fin m → Polynomial (MvPolynomial (Fin n) ℝ)),
      IsRayleighSOS A B i g →
      ∃ R : Matrix (Fin m) (Fin n) ℝ,
        B = Rᵀ * R ∧ B.rank ≤ m ∧
        ∀ j, g j = Polynomial.C (∑ k, MvPolynomial.C (R j k) * cofV A i k)) := by
  constructor
  · obtain ⟨f, hf⟩ := chart_sos_upper_bound (cofV A i) B hB
    refine ⟨fun j => Polynomial.C (f j), ?_⟩
    intro t z
    simp [Polynomial.map_C, Polynomial.eval_C, rayleighF_eq, rayDelta_eq A B hA, hf]
  · intro m g hg
    have hsos : ∀ (t : ℝ) (z : Fin n → ℝ),
        (∑ j, ((Polynomial.map (MvPolynomial.eval z) (g j)).eval t) ^ 2) =
          (fun k => MvPolynomial.eval z (cofV A i k)) ⬝ᵥ B *ᵥ
            (fun k => MvPolynomial.eval z (cofV A i k)) := by
      intro t z
      rw [hg t z, rayleighF_eq, rayDelta_eq A B hA]
    obtain ⟨f, hf_sos, hf_eq⟩ := extra_variable_elim g _ hsos
    obtain ⟨R, hBR, hrank, hR⟩ := connected_cof_rigidity A hA hc i B hB f hf_sos
    refine ⟨R, hBR, hrank, ?_⟩
    intro j
    have hmap : ∀ z : Fin n → ℝ,
        Polynomial.map (MvPolynomial.eval z) (g j) =
          Polynomial.map (MvPolynomial.eval z)
            (Polynomial.C (∑ k, MvPolynomial.C (R j k) * cofV A i k)) := by
      intro z
      apply Polynomial.funext
      intro t
      rw [hf_eq t z j, hR z j, Polynomial.map_C, Polynomial.eval_C]
      simp [Matrix.mulVec, dotProduct]
    ext1
    ext1 d
    apply MvPolynomial.funext
    intro z
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, hmap z]

theorem rayleigh_sos_length {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (hc : ∀ a b : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) a b)
    (i : Fin n) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef) :
    IsLeast {m : ℕ | ∃ g : Fin m → Polynomial (MvPolynomial (Fin n) ℝ), IsRayleighSOS A B i g}
      B.rank := by
  obtain ⟨h_upper, h_lower⟩ := theorem_3_1 A hA hc i B hB
  refine ⟨h_upper, ?_⟩
  rintro m ⟨g, hg⟩
  obtain ⟨_, _, hrank, _⟩ := h_lower m g hg
  exact hrank

#print axioms theorem_3_1
#print axioms rayleigh_sos_length

end SAC
