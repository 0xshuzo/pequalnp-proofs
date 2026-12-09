import Mathlib
namespace MatchingRectangleFloor.EvenRadial
open Finset

theorem across (t r : ℕ) (h : r<t) : (r+1)*t.choose (r+1)=(t-r)*t.choose r := by
  have h0 := Nat.choose_mul_factorial_mul_factorial (show r≤t by omega)
  have h1 := Nat.choose_mul_factorial_mul_factorial (show r+1≤t by omega)
  have dx : t-r=(t-(r+1))+1 := by omega
  apply Nat.eq_of_mul_eq_mul_right (show 0<r.factorial*(t-(r+1)).factorial by positivity)
  calc
    _ = t.factorial := by rw [Nat.factorial_succ] at h1; simpa only [mul_comm,mul_assoc,mul_left_comm] using h1
    _ = _ := by rw [←h0,dx,Nat.factorial_succ];ring

theorem double_step (t r : ℕ) (h : r<t) :
    (2*r+1)*(2*t).choose (2*(r+1))*t.choose r =
      (2*t-2*r-1)*(2*t).choose (2*r)*t.choose (r+1) := by
  have a := across (2*t) (2*r) (by omega)
  have b := across (2*t) (2*r+1) (by omega)
  have c := across t r h
  rw [show 2*r+1+1=2*(r+1) by omega,show 2*t-(2*r+1)=2*t-2*r-1 by omega] at b
  rw [show 2*t-2*r=2*(t-r) by omega] at a
  apply Nat.eq_of_mul_eq_mul_right (show 0<2*(r+1) by omega)
  calc
    _ = (2*r+1)*((2*(r+1))*(2*t).choose (2*(r+1)))*t.choose r := by ring
    _ = (2*t-2*r-1)*((2*r+1)*(2*t).choose (2*r+1))*t.choose r := by rw [b];ring
    _ = (2*t-2*r-1)*(2*t).choose (2*r)*2*((t-r)*t.choose r) := by rw [a];ring
    _ = _ := by rw [←c];ring

def term (t r : ℕ) : ℚ := (-1)^r*((2*t).choose (2*r):ℚ)/(t.choose r:ℚ)

theorem consecutive (t r : ℕ) (h : r<t) :
    (2*(r:ℚ)+1)*term t (r+1) = -(2*(t:ℚ)-2*r-1)*term t r := by
  have hr : 0<t.choose r := Nat.choose_pos (by omega)
  have hs : 0<t.choose (r+1) := Nat.choose_pos (by omega)
  have e : (2*(r:ℚ)+1)*((2*t).choose (2*(r+1)):ℚ)*(t.choose r:ℚ)=
      ((2*t-2*r-1:ℕ):ℚ)*((2*t).choose (2*r):ℚ)*(t.choose (r+1):ℚ) := by exact_mod_cast double_step t r h
  rw [Nat.cast_sub (by omega : 1≤2*t-2*r),Nat.cast_sub (by omega : 2*r≤2*t)] at e
  push_cast at e
  unfold term
  rw [pow_succ]
  field_simp [ne_of_gt (show (0:ℚ)<t.choose r by exact_mod_cast hr),ne_of_gt (show (0:ℚ)<t.choose (r+1) by exact_mod_cast hs)]
  linear_combination -((-1:ℚ)^r)*e

theorem boundary (t : ℕ) :
    2*(1-(t:ℚ))*(∑ r∈range (t+1),term t r)=1+(-1:ℚ)^t := by
  have tel (n : ℕ) (hn : n≤t) :
      2*(1-(t:ℚ))*(∑ r∈range n,term t r)=(2*(n:ℚ)-1)*term t n+term t 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have adj := consecutive t n (by omega)
      rw [sum_range_succ,mul_add,ih (by omega)]
      push_cast
      linear_combination -adj
  have zero : term t 0=1 := by simp [term]
  have last : term t t=(-1:ℚ)^t := by simp [term]
  rw [sum_range_succ,mul_add,tel t le_rfl,zero,last];ring

/-- The all-positive Krawtchouk column after eliminating paired signs.
For even t its denominator is 1−t², including t=0. -/
theorem even_endpoint (u : ℕ) :
    (1-(2*(u:ℚ))^2)*((∑ r∈range (2*u+1),term (2*u) r)/(2*u+1))=1 := by
  have e := boundary (2*u)
  rw [pow_mul] at e
  norm_num at e
  have p : (2*(u:ℚ)+1)≠0 := by positivity
  field_simp [p]
  linear_combination ((2*(u:ℚ)+1)/2)*e

theorem odd_endpoint (u : ℕ) :
    (∑ r∈range (2*u+2),term (2*u+1) r)=0 := by
  by_cases z : u=0
  · subst u;norm_num [term,sum_range_succ,Nat.choose]
  · have e := boundary (2*u+1)
    rw [pow_succ,pow_mul] at e
    norm_num at e
    have ne : 2*(1-((2*u+1:ℕ):ℚ))≠0 := by exact ne_of_lt (by push_cast; have : (0:ℚ)<u := by exact_mod_cast Nat.pos_of_ne_zero z;linarith)
    exact (mul_eq_zero.mp (by simpa using e : 2*(1-((2*u+1:ℕ):ℚ))*(∑ r∈range (2*u+1+1),term (2*u+1) r)=0)).resolve_left ne
end MatchingRectangleFloor.EvenRadial
