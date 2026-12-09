import Mathlib

namespace AndreevFloor

theorem fourth_pow_le_exp {d : ℕ} (ht : 16 ≤ d) : d^4 ≤ 2^d := by
  induction d, ht using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have step : 16*(d+1) ≤ 17*d := by omega
    have powstep := Nat.pow_le_pow_left step 4
    have adm : (d+1)^4 ≤ 2*d^4 := by nlinarith only [powstep]
    rw [pow_succ (2:ℕ) d]
    omega

/-- Choose the least d with 16m ≤ 2^d; under this explicit threshold its cubic
loss times 32c is at most m. No asymptotic library is needed. -/
theorem logarithmic_choice (m t : ℕ) (c : ℝ) (t16 : 16 ≤ t) (ct : 1024*c ≤ (t:ℝ))
    (mt : 2^t ≤ m) (enc : 16*m ≤ 2^m) :
    ∃ d : ℕ, 0 < d ∧ d ≤ m ∧ 16*m ≤ 2^d ∧ 32*c*(d:ℝ)^3 ≤ (m:ℝ) ∧
      (m:ℝ)*Real.exp (-(d:ℝ)) ≤ 1/2 := by
  classical
  have ex : ∃ d : ℕ, 16*m ≤ 2^d := ⟨m,enc⟩
  let d := Nat.find ex
  have lower : 16*m ≤ 2^d := Nat.find_spec ex
  have dm : d ≤ m := Nat.find_min' ex enc
  have td : t ≤ d := by
    by_contra! less
    have pp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt less)
    rw [pow_succ] at pp
    have pos : 0 < (2:ℕ)^d := by positivity
    omega
  have dz : 0 < d := by omega
  have notlow : ¬ 16*m ≤ 2^(d-1) := Nat.find_min ex (show d-1 < d by omega)
  have succform : 2^d = 2^(d-1)*2 := by
    rw [←pow_succ]; congr 1; omega
  have upper : 2^d ≤ 32*m := by omega
  have quart : d^4 ≤ 32*m := (fourth_pow_le_exp (by omega)).trans upper
  have dcast : (t:ℝ) ≤ (d:ℝ) := by exact_mod_cast td
  have qcast : (d:ℝ)^4 ≤ 32*(m:ℝ) := by exact_mod_cast quart
  have price : 32*c*(d:ℝ)^3 ≤ (m:ℝ) := by
    have pos : 0 ≤ (d:ℝ)^3 := by positivity
    nlinarith only [qcast,mul_le_mul_of_nonneg_right (ct.trans dcast) pos]
  refine ⟨d,dz,dm,lower,price,?_⟩
  have expOne : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have en : (2:ℝ)^d ≤ Real.exp (d:ℝ) := by
    calc
      _ ≤ (Real.exp 1)^d := pow_le_pow_left₀ (by norm_num) expOne _
      _ = Real.exp (d:ℝ) := by rw [←Real.exp_nat_mul]; simp
  have cnt : 16*(m:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast lower
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith [Nat.cast_nonneg m (α:=ℝ)]

end AndreevFloor
