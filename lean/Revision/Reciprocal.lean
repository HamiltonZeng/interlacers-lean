import Revision.Slice

namespace Revision
open Matrix SAC MvPolynomial
noncomputable section
variable {n m : ℕ}
local notation "Vec" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

def invCoords (S : Finset (Fin n)) (z : Vec) : Vec :=
  fun i => if i ∈ S then (z i)⁻¹ else z i

def signCoords (S : Finset (Fin n)) (z : Vec) : Vec :=
  fun i => if i ∈ S then -(z i) else z i

def weight (S : Finset (Fin n)) (z : Vec) := ∏ j ∈ S, z j

@[simp] theorem inv_twice (S : Finset (Fin n)) (z : Vec) :
    invCoords S (invCoords S z) = z := by
  funext i
  by_cases h : i ∈ S <;> simp [invCoords,h]

@[simp] theorem sign_twice (S : Finset (Fin n)) (z : Vec) :
    signCoords S (signCoords S z) = z := by
  funext i
  by_cases h : i ∈ S <;> simp [signCoords,h]

theorem inv_positive (S : Finset (Fin n)) {z : Vec} (hz : Positive z) :
    Positive (invCoords S z) := by
  intro i
  unfold invCoords
  split
  · exact inv_pos.mpr (hz i)
  · exact hz i

theorem weight_pos (S : Finset (Fin n)) {z : Vec} (hz : Positive z) :
    0 < weight S z := Finset.prod_pos fun j _ => hz j

theorem weight_inv (S : Finset (Fin n)) (z : Vec) (i : Fin n) :
    weight (S.erase i) (invCoords S z) = (weight (S.erase i) z)⁻¹ := by
  rw [weight,weight,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j hj => ite_eq_left (Finset.mem_erase.mp hj).2

theorem inv_update (S : Finset (Fin n)) (z : Vec) (i : Fin n) (t : ℝ) :
    invCoords S (Function.update z i t) =
    Function.update (invCoords S z) i (if i ∈ S then t⁻¹ else t) := by
  funext j
  by_cases h : j = i <;> simp [invCoords,h]

theorem weight_update (S : Finset (Fin n)) (z : Vec) (i : Fin n) (t : ℝ) :
    weight S (Function.update z i t) =
    (if i ∈ S then t else 1) * weight (S.erase i) z := by
  have e : weight (S.erase i) (Function.update z i t) = weight (S.erase i) z :=
    Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  by_cases h : i ∈ S
  · rw [ite_eq_left h, ← e]
    unfold weight
    simpa using (Finset.mul_prod_erase S (Function.update z i t) h).symm
  · rw [ite_eq_right h,one_mul,Finset.erase_eq_of_notMem h]
    simpa [h] using e

-- Clearing the reciprocal coordinates preserves separate affinity. A summand
-- for the mixed difference at i has no dependence on that coordinate.
theorem clear_separate (S : Finset (Fin n)) (i : Fin n) (f : Vec → ℝ)
    (hs : Separate f) (hi : ∀ z, Positive z → ∀ t, 0 < t → f (Function.update z i t) = f z) :
    Separate (fun z => weight (S.erase i) z * f (invCoords S z)) := by
  intro z hz j
  obtain ⟨a,b,he⟩ := hs _ (inv_positive S hz) j
  let c := weight ((S.erase i).erase j) z
  by_cases e : j = i
  · subst j
    refine ⟨c * f (invCoords S z), 0, fun t ht => ?_⟩
    dsimp
    rw [weight_update,inv_update,hi _ (inv_positive S hz) _ (by split; exact inv_pos.mpr ht; exact ht)]
    simp [c]
  by_cases h : j ∈ S
  · refine ⟨c*b,c*a,fun t ht => ?_⟩
    dsimp
    rw [weight_update,inv_update,ite_eq_left h,ite_eq_left (Finset.mem_erase.mpr ⟨e,h⟩),
      he _ (inv_pos.mpr ht)]
    simp only [smul_eq_mul,c]
    field_simp
    ring
  · refine ⟨c*a,c*b,fun t ht => ?_⟩
    dsimp
    rw [weight_update,inv_update,ite_eq_right h,ite_eq_right (by simp [h] : j ∉ S.erase i),he _ ht]
    simp only [smul_eq_mul,c]
    ring

theorem signs_polynomial (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) :
    ∃ q : MvPolynomial (Fin n) ℝ, ∀ z, eval z q = eval (signCoords S z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a,fun z => by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun z => by rw [map_add,map_add,hu,hv]⟩
  | mul_X p j hp =>
    obtain ⟨u,hu⟩ := hp
    refine ⟨u * (if j ∈ S then -X j else X j),fun z => ?_⟩
    by_cases h : j ∈ S <;> simp [h,hu,signCoords]

#print axioms clear_separate

-- The same matrix R works at every point, including pairs at which the
-- reciprocal coordinates differ. No chart-by-chart choice of factors occurs.
theorem reciprocal_rigidity (A B : Mat) (ha : A.IsSymm)
    (hc : ∀ j k : Fin n, Relation.ReflTransGen (fun u v => A v u ≠ 0) j k)
    (hb : B.PosSemidef) (S : Finset (Fin n)) (i : Fin n) (f : Fin m → Vec → ℝ)
    (hs : ∀ j, Separate (f j))
    (hi : ∀ j z, Positive z → ∀ t, 0 < t → f j (Function.update z i t) = f j z)
    (energy : ∀ z, Positive z → (∑ j, (f j z)^2) = (weight (S.erase i) z)^2 *
      (col A i (signCoords S (invCoords S z)) ⬝ᵥ B *ᵥ col A i (signCoords S (invCoords S z)))) :
    ∃ R : Matrix (Fin m) (Fin n) ℝ, B = Rᵀ * R ∧ B.rank ≤ m ∧
      ∀ z, Positive z → ∀ j, f j z = weight (S.erase i) z *
        (R *ᵥ col A i (signCoords S (invCoords S z))) j := by
  choose p hp using fun j => polynomial_on_box _ (clear_separate S i (f j) (hs j) (hi j))
  choose g hg using fun j => signs_polynomial S (p j)
  let Q := ∑ u, cofV A i u * ∑ v, C (B u v) * cofV A i v
  have he (w : Vec) : eval w Q = col A i w ⬝ᵥ B *ᵥ col A i w := by
    simp [Q,col,dotProduct,Matrix.mulVec]
  obtain ⟨q,hq⟩ := signs_polynomial S Q
  have eq : (∑ j, (p j)^2) = q := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite _)
    intro z hz
    have pos : Positive z := fun j => hz j (Set.mem_univ j)
    simp only [map_sum,map_pow,hp _ z pos,mul_pow,← Finset.mul_sum,hq,he,
      energy _ (inv_positive S pos),weight_inv,inv_twice]
    field_simp [(weight_pos (S.erase i) pos).ne']
  have sos (z : Vec) : (∑ j, (eval z (g j))^2) = col A i z ⬝ᵥ B *ᵥ col A i z := by
    simp only [hg, ← map_pow, ← map_sum, eq, hq, sign_twice, he]
  obtain ⟨R,hr,hm,ht⟩ := connected_cof_rigidity A ha hc i B hb g sos
  refine ⟨R,hr,hm,fun z hz j => ?_⟩
  have t := ht (signCoords S (invCoords S z)) j
  rw [hg,sign_twice,hp _ _ (inv_positive S hz),inv_twice,weight_inv] at t
  change _ = _ * (R *ᵥ (fun k => eval (signCoords S (invCoords S z)) (cofV A i k))) j
  rw [← t,← mul_assoc,mul_inv_cancel₀ (weight_pos _ hz).ne',one_mul]

#print axioms reciprocal_rigidity
end
end Revision
