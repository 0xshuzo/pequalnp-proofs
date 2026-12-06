import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_171444_aux.OracleStep
open Finset
variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq J]

def matrix (base : V→V→ℝ) (free : V→V→Bool) (slot : V→V→J) (y : J→ℝ) (i k : V) :=
  base i k + if free i k then y (slot i k) else 0

def test (M : V→V→ℝ) (w : V→ℝ) := ∑i,∑k,w i*w k*M i k

def normal (free : V→V→Bool) (slot : V→V→J) (w : V→ℝ) (j : J) :=
  ∑i,∑k,if free i k=true ∧ slot i k=j then w i*w k else 0

theorem cut_identity (base : V→V→ℝ) (free : V→V→Bool) (slot : V→V→J) (w : V→ℝ) (y z : J→ℝ) :
    (∑j,normal free slot w j * (z j-y j)) =
      test (matrix base free slot z) w - test (matrix base free slot y) w := by
  classical
  simp only [normal,Finset.sum_mul,test,←Finset.sum_sub_distrib]
  conv_lhs => rw [Finset.sum_comm];enter [2,i];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  cases h : free i k <;> simp [h,matrix,ite_mul] <;> ring

theorem separating (base : V→V→ℝ) (free : V→V→Bool) (slot : V→V→J) (w : V→ℝ) (y z : J→ℝ)
    (bad : test (matrix base free slot y) w≤0) (strict : 0<test (matrix base free slot z) w) :
    0<∑j,normal free slot w j * (z j-y j) := by
  rw [cut_identity]
  linarith

theorem half_ellipsoid {m t z : ℝ} (dim : 2≤m) (lo : 0≤t) (hi : t≤1) (ball : t^2+z≤1) :
    ((m+1)*t-1)^2 + (m^2-1)*z≤m^2 := by
  have a : 0≤m^2-1 := by nlinarith
  have h:=mul_le_mul_of_nonneg_left (show z≤1-t^2 by linarith) a
  have b:=mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (show 0≤2*(m+1) by linarith) lo) (show t-1≤0 by linarith)
  nlinarith only [h,b]

private theorem bernoulli (u : ℝ) (a : 0≤u) (b : u≤1) (k : ℕ) :
    1-k*u ≤ (1-u)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have step:=mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr b)
    have term:=mul_nonneg (show 0≤(k:ℝ) by positivity) (sq_nonneg u)
    nlinarith only [step,term]

theorem square_volume_ratio (m : ℕ) (dim : 2≤m) :
    ((m:ℝ)^2/((m:ℝ)^2-1))^m * (((m:ℝ)-1)/(m+1)) ≤ (m:ℝ)/(m+1) := by
  let x : ℝ := m
  have hx : 2≤x := by change (2:ℝ)≤(m:ℝ);exact_mod_cast dim
  have xp : 0<x := by linarith
  have xp1 : 0<x+1 := by linarith
  have hp : 0<x^2-1 := by nlinarith
  have u1 : 1/x^2≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have key := bernoulli (1/x^2) (by positivity) u1 m
  change 1-x*(1/x^2) ≤ (1-1/x^2)^m at key
  rw [show 1-x*(1/x^2)=(x-1)/x by field_simp,
      show 1-1/x^2=(x^2-1)/x^2 by field_simp,div_pow] at key
  have num := (div_le_div_iff₀ xp (pow_pos (sq_pos_of_pos xp) m)).mp key
  change (x^2/(x^2-1))^m*((x-1)/(x+1))≤x/(x+1)
  rw [div_pow,div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hp _) xp1) xp1).mpr
  have z:=mul_le_mul_of_nonneg_right num (le_of_lt xp1)
  nlinarith only [z]

end PEqualNP.Outside.L_meta_171444_aux.OracleStep
