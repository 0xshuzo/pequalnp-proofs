import PEqualNP.Outside.L_meta_10006

namespace RowTariff
open Finset PEqualNP.Outside.L_meta_10006
open scoped BigOperators

def price (d : ℕ) := if d = 0 then 0 else 317 + 95*d - 20*(d%2)

private theorem arithmetic (d : Fin 83) :
    1000*(120*d.val^2) ≤ price d.val * ((25+d.val)^2 + 120*d.val^2) := by
  revert d
  decide +kernel

theorem localPrice (d q : ℕ) (hd : d ≤ 82) (hq : q ≤ d^2)
    (positive : 0 < (25+(d:ℝ))^2+125*(q:ℝ)-5*(d:ℝ)^2) :
    1000 * projectionLoss d q ≤ price d := by
  have ha := arithmetic ⟨d,by omega⟩
  change 1000*(120*d^2) ≤ price d * ((25+d)^2+120*d^2) at ha
  have hr : (1000:ℝ)*(120*(d:ℝ)^2) ≤ (price d:ℝ)*((25+(d:ℝ))^2+120*(d:ℝ)^2) := by
    exact_mod_cast ha
  have qd : (q:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hq
  let z := (25+(d:ℝ))^2+125*(q:ℝ)-5*(d:ℝ)^2
  have hz : 0 < z := positive
  have he : z ≤ (25+(d:ℝ))^2+120*(d:ℝ)^2 := by dsimp [z]; linarith
  change 1000*(1-(25+(d:ℝ))^2/z) ≤ _
  rw [mul_sub, mul_one, ← mul_div_assoc]
  suffices h : 1000-(price d:ℝ) ≤ 1000*(25+(d:ℝ))^2/z by linarith
  rw [le_div_iff₀ hz]
  by_cases hp : (0:ℝ) ≤ 1000-(price d:ℝ)
  · have hb := mul_le_mul_of_nonneg_left he hp
    nlinarith only [hb,hr]
  · have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) hz.le
    nlinarith only [hm,sq_nonneg (25+(d:ℝ))]

private theorem squares (f : V → ℕ) : ∑ j, (f j)^2 ≤ (∑ j, f j)^2 := by
  have h (s : Finset V) : ∑ j ∈ s, (f j)^2 ≤ (∑ j ∈ s, f j)^2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [sum_insert ha]
      nlinarith only [ih, Nat.zero_le (f a * ∑ j ∈ s, f j)]
  exact h univ

theorem physical {k : ℕ} (R : Fin k → Box) (budget : k ≤ 17)
    (good : ∀ t, Area.Moments.EmptyRectangle matrix (R t).1 (R t).2)
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (bounded : ∀ i, rowLoad matrix R i ≤ 82) :
    14000 ≤ ∑ i, price (rowLoad matrix R i) := by
  have goodT (t : Fin k) : Area.Moments.EmptyRectangle (transposeMatrix matrix) (flip R t).1 (flip R t).2 :=
    fun j hj i hi => good t i hi j hj
  have coverT (j i : V) (h : transposeMatrix matrix j i = false) :
      ∃ t, j ∈ (flip R t).1 ∧ i ∈ (flip R t).2 := by
    obtain ⟨t,hi,hj⟩ := covers i j h
    exact ⟨t,hj,hi⟩
  have onesT (j i : V) (h : transposeMatrix matrix j i = false) :
      PEqualNP.Outside.L_meta_10006.code i j = 1 := by
    change matrix i j = false at h
    simp [PEqualNP.Outside.L_meta_10006.code,h]
  obtain ⟨den,proj⟩ := row_loss_data R (fun j i => PEqualNP.Outside.L_meta_10006.code i j)
    goodT coverT row_counts onesT signedData_transpose
  have h := Finset.sum_le_sum (s := (univ : Finset V)) (fun i _ =>
    localPrice (rowLoad matrix R i) _ (bounded i) (squares _) (den i))
  rw [← Finset.mul_sum] at h
  have hk : (k:ℝ) ≤ 17 := by exact_mod_cast budget
  have answer : (14000:ℝ) ≤ ∑ i, (price (rowLoad matrix R i):ℝ) := by linarith
  exact_mod_cast answer
end RowTariff
