import Mathlib

namespace AndreevFloor.BlockHit

def atom (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1-p)/2

def dead (p : ℝ) (r : Option Bool) : ℝ := if r = none then 0 else atom p r

theorem atom_total (p : ℝ) : ∑ r : Option Bool, atom p r = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [atom] <;> ring

theorem dead_total (p : ℝ) : ∑ r : Option Bool, dead p r = 1-p := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [dead, atom] <;> ring

def allWeight (p : ℝ) (x : Fin b → Option Bool) : ℝ := ∏ j, atom p (x j)
def deadWeight (p : ℝ) (x : Fin b → Option Bool) : ℝ := ∏ j, dead p (x j)
def hitWeight (p : ℝ) (x : Fin b → Option Bool) : ℝ := allWeight p x - deadWeight p x

theorem hit_indicator (p : ℝ) (x : Fin b → Option Bool) :
    hitWeight p x = if (∃ j, x j = none) then allWeight p x else 0 := by
  classical
  by_cases h : ∃ j, x j = none
  · obtain ⟨j,hj⟩ := h
    have e : deadWeight p x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [dead, hj])
    simp [hitWeight, e, (show ∃ j, x j = none from ⟨j,hj⟩)]
  · have hn (j : Fin b) : x j ≠ none := fun hj => h ⟨j,hj⟩
    simp [h,hitWeight,deadWeight,allWeight,dead,hn]

theorem single_mass (p : ℝ) (b : ℕ) :
    ∑ x : Fin b → Option Bool, hitWeight p x = 1-(1-p)^b := by
  simp only [hitWeight,allWeight,deadWeight,Finset.sum_sub_distrib]
  rw [←Fintype.prod_sum,←Fintype.prod_sum]
  simp [atom_total, dead_total]

theorem joint_mass (p : ℝ) (b : Fin m → ℕ) :
    (∑ x : (i : Fin m) → Fin (b i) → Option Bool, ∏ i, hitWeight p (x i)) =
    ∏ i, (1-(1-p)^(b i)) := by
  rw [←Fintype.prod_sum]
  simp only [single_mass]

theorem product_union {I : Type*} [DecidableEq I] (s : Finset I) (q : I → ℝ)
    (lo : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1) :
    1-(∑ i ∈ s, q i) ≤ ∏ i ∈ s, (1-q i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have nonneg : 0 ≤ ∑ i ∈ s,q i := Finset.sum_nonneg (fun i _ => lo i)
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hi a))
    nlinarith [mul_nonneg (lo a) nonneg]

theorem joint_lower (p d : ℝ) (b : Fin m → ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (coverage : ∀ i, d ≤ p*(b i : ℝ))
    (small : (m : ℝ)*Real.exp (-d) ≤ 1/2) :
    1/2 ≤ ∑ x : (i : Fin m) → Fin (b i) → Option Bool, ∏ i, hitWeight p (x i) := by
  have decay (i : Fin m) : (1-p)^(b i) ≤ Real.exp (-d) := by
    calc
      _ ≤ (Real.exp (-p))^(b i) := by
        apply pow_le_pow_left₀ (sub_nonneg.mpr hp1)
        linarith [Real.add_one_le_exp (-p)]
      _ = Real.exp (-(p*(b i : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ Real.exp (-d) := Real.exp_le_exp.mpr (neg_le_neg (coverage i))
  have hs : (∑ i, (1-p)^(b i)) ≤ (m : ℝ)*Real.exp (-d) := by
    calc
      _ ≤ ∑ _i : Fin m, Real.exp (-d) := Finset.sum_le_sum (fun i _ => decay i)
      _ = _ := by simp
  have u := product_union (Finset.univ : Finset (Fin m)) (fun i => (1-p)^(b i))
    (fun i => pow_nonneg (sub_nonneg.mpr hp1) _)
    (fun i => pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith) _)
  rw [joint_mass]
  linarith

end AndreevFloor.BlockHit
