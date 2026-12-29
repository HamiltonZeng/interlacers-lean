module

public import SAC.ChartData
public import SAC.UnivarSOS

public section

namespace SAC

open scoped Matrix

theorem gram_coefficients {n m : ℕ}
    (v : Fin n → MvPolynomial (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin n) ℝ)
    (hB : B = Rᵀ * R)
    (g : Fin m → Polynomial (MvPolynomial (Fin n) ℝ))
    (hg : ∀ j, g j = Polynomial.C (∑ k, MvPolynomial.C (R j k) * v k))
    (a b : ℕ) (u w : Fin n →₀ ℕ) :
    (∑ j, ((g j).coeff a).coeff u * ((g j).coeff b).coeff w) =
      if a = 0 ∧ b = 0 then
        (fun k => (v k).coeff u) ⬝ᵥ B *ᵥ (fun k => (v k).coeff w)
      else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [hg, Polynomial.coeff_C_zero, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  · simp only [hg, Polynomial.coeff_C]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => h ⟨ha, hb⟩
      simp [hb]
    · simp [ha]

#print axioms gram_coefficients

end SAC
