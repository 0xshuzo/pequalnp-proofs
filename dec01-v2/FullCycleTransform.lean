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
  linear_combination -e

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
    exact e.resolve_left z
end MatchingRectangleFloor.EvenRadial
namespace MatchingRectangleFloor.EvenRadial
open Finset Polynomial
abbrev Poly := Polynomial ℚ
def kernel (t r : ℕ) : ℚ := (-1)^r/((t+1:ℚ)*(t.choose r:ℚ))
noncomputable def integral (t : ℕ) (P : Poly) := ∑ r∈range (t+1),kernel t r*P.coeff (2*r)

theorem up (t r : ℕ) (h : r≤t) : (r+1)*(t+1).choose (r+1)=(t+1)*t.choose r ∧
    (t+1-r)*(t+1).choose r=(t+1)*t.choose r := by
  have c : (r+1)*t.choose (r+1)=(t-r)*t.choose r := by
    by_cases e : r=t
    · subst r;simp
    · exact across t r (by omega)
  have step := across (t+1) r (by omega)
  have first : (r+1)*(t+1).choose (r+1)=(t+1)*t.choose r := by
    rw [Nat.choose_succ_succ]
    nlinarith only [c,congrArg (fun j : ℕ => j*t.choose r) (show t-r+r=t by omega)]
  exact ⟨first,step.symm.trans first⟩

theorem kernel_contract (t r : ℕ) (h : r≤t) :
    kernel (t+1) r-kernel (t+1) (r+1)=kernel t r := by
  obtain ⟨l,k⟩ := up t r h
  have root : (t:ℚ)+1>0 := by positivity
  have n : (t.choose r:ℚ)>0 := by exact_mod_cast Nat.choose_pos h
  have v : ((t+1).choose r:ℚ)>0 := by exact_mod_cast Nat.choose_pos (show r≤t+1 by omega)
  have w : ((t+1).choose (r+1):ℚ)>0 := by exact_mod_cast Nat.choose_pos (show r+1≤t+1 by omega)
  have lR : ((r:ℚ)+1)*((t+1).choose (r+1):ℚ)=((t:ℚ)+1)*(t.choose r:ℚ) := by exact_mod_cast l
  have kR : (((t+1-r:ℕ):ℚ))*((t+1).choose r:ℚ)=((t:ℚ)+1)*(t.choose r:ℚ) := by exact_mod_cast k
  rw [Nat.cast_sub (by omega : r≤t+1)] at kR
  push_cast at kR
  have iv : (1:ℚ)/((t+1).choose r:ℚ)=(t+1-r:ℚ)/(((t:ℚ)+1)*(t.choose r:ℚ)) :=
    (div_eq_div_iff (ne_of_gt v) (ne_of_gt (mul_pos root n))).mpr (by linarith only [kR])
  have iw : (1:ℚ)/((t+1).choose (r+1):ℚ)=(r+1:ℚ)/(((t:ℚ)+1)*(t.choose r:ℚ)) :=
    (div_eq_div_iff (ne_of_gt w) (ne_of_gt (mul_pos root n))).mpr (by linarith only [lR])
  simp only [one_div] at iv iw
  unfold kernel
  rw [pow_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,iv,iw]
  field_simp
  ring

theorem contraction (t : ℕ) (P : Poly) (top : P.coeff (2*(t+1))=0) :
    integral (t+1) ((1-X^2)*P)=integral t P := by
  let lost := fun r : ℕ => if r=0 then (0:ℚ) else P.coeff (2*(r-1))
  have c (r : ℕ) : ((1-X^2)*P).coeff (2*r)=P.coeff (2*r)-lost r := by
    cases r with
    | zero => simp [lost,sub_mul]
    | succ r =>
      simp only [sub_mul,one_mul,coeff_sub]
      change _=P.coeff (2*(r+1))-(if r+1=0 then 0 else P.coeff (2*(r+1-1)))
      rw [show 2*(r+1)=2*r+2 by ring,coeff_X_pow_mul]
      simp
  have l : (∑ r∈range (t+1+1),kernel (t+1) r*lost r)=∑ r∈range (t+1),kernel (t+1) (r+1)*P.coeff (2*r) := by
    rw [sum_range_succ'];simp [lost]
  have hi : (∑ r∈range (t+1+1),kernel (t+1) r*P.coeff (2*r))=∑ r∈range (t+1),kernel (t+1) r*P.coeff (2*r) := by
    rw [sum_range_succ,top,mul_zero,add_zero]
  unfold integral
  simp only [c,mul_sub,sum_sub_distrib]
  rw [l,hi,←sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  rw [←sub_mul,kernel_contract t r (by have := mem_range.mp hr;omega)]

noncomputable def signs (a d : ℕ) (s : ℚ) : Poly := (1-X^2)^a*(1+C s*X)^(2*d)
theorem removal (a d : ℕ) (s : ℚ) : integral (a+d) (signs a d s)=integral d (signs 0 d s) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have degree : (signs a d s).natDegree ≤ 2*(a+d) := by
      unfold signs
      have first : ((1:Poly)-X^2).natDegree≤2 := by compute_degree
      have last : ((1:Poly)+C s*X).natDegree≤1 := by compute_degree
      have one := natDegree_pow_le (p:=(1:Poly)-X^2) (n:=a)
      have two := natDegree_pow_le (p:=(1:Poly)+C s*X) (n:=2*d)
      apply (natDegree_mul_le ..).trans
      nlinarith only [one,two,Nat.mul_le_mul_left a first,Nat.mul_le_mul_left (2*d) last]
    have top := coeff_eq_zero_of_natDegree_lt (p:=signs a d s) (n:=2*((a+d)+1)) (by omega)
    have factorStep : signs (a+1) d s=(1-X^2)*signs a d s := by unfold signs;rw [pow_succ];ring
    rw [show a+1+d=(a+d)+1 by omega,factorStep,contraction _ _ top,ih]

theorem linear_expand (n : ℕ) (s : ℚ) :
    ((1:Poly)+C s*X)^n=∑ i∈range (n+1),C (s^i*(n.choose i:ℚ))*X^i := by
  rw [add_comm,add_pow]
  apply sum_congr rfl
  intro i _
  simp [mul_pow,Polynomial.C_pow];ring

theorem linear_coeff (n k : ℕ) (s : ℚ) :
    (((1:Poly)+C s*X)^n).coeff k=s^k*(n.choose k:ℚ) := by
  rw [linear_expand]
  have sums {J : Type} (T : Finset J) (f : J→Poly) : (∑ i∈T,f i).coeff k=∑ i∈T,(f i).coeff k := by
    classical
    induction T using Finset.induction_on with | empty => simp | insert i T hi ih => simp [hi,ih]
  simp only [sums,coeff_C_mul_X_pow]
  by_cases h : k≤n
  · simp [h,mem_range,show k<n+1 by omega,eq_comm]
  · simp [mem_range,show ¬k<n+1 by omega,Nat.choose_eq_zero_of_lt (by omega : n<k),eq_comm]

theorem oriented_end (d : ℕ) {s : ℚ} (sgn : s^2=1) :
    integral d (signs 0 d s)=(∑ r∈range (d+1),term d r)/(d+1) := by
  unfold integral
  rw [sum_div]
  apply sum_congr rfl
  intro r _
  rw [show signs 0 d s=((1:Poly)+C s*X)^(2*d) by simp [signs],linear_coeff,pow_mul,sgn,one_pow,one_mul]
  simp only [kernel,term,div_eq_mul_inv,mul_inv_rev];ring

theorem even_transform (a u : ℕ) {s : ℚ} (sgn : s^2=1) :
    (1-(2*(u:ℚ))^2)*integral (a+2*u) (signs a (2*u) s)=1 := by
  rw [removal,oriented_end _ sgn];push_cast;exact even_endpoint u

theorem odd_transform (a u : ℕ) {s : ℚ} (sgn : s^2=1) :
    integral (a+(2*u+1)) (signs a (2*u+1) s)=0 := by
  rw [removal,oriented_end _ sgn,odd_endpoint];simp
end MatchingRectangleFloor.EvenRadial

namespace MatchingRectangleFloor.EvenRadial
open Polynomial
theorem positive_majority (a d : ℕ) :
    ((1:Poly)-X)^a*(1+X)^(a+2*d)=signs a d 1 := by
  unfold signs
  rw [pow_add,←mul_assoc,←mul_pow]
  simp only [map_one,one_mul]
  rw [show ((1:Poly)-X)*(1+X)=1-X^2 by ring]
theorem negative_majority (a d : ℕ) :
    ((1:Poly)-X)^(a+2*d)*(1+X)^a=signs a d (-1) := by
  unfold signs
  rw [pow_add]
  rw [mul_right_comm,←mul_pow]
  simp only [map_neg,map_one,neg_one_mul]
  rw [show ((1:Poly)-X)*(1+X)=1-X^2 by ring,sub_eq_add_neg (1:Poly) X]

/-- The exact even Walsh coefficient depends only on the difference between the
numbers of opposite signs. -/
theorem full_even (t w u : ℕ) (hw : w≤2*t) (hd : t-w+(w-t)=2*u) :
    (1-(2*(u:ℚ))^2)*integral t (((1:Poly)-X)^w*(1+X)^(2*t-w))=1 := by
  by_cases lo : w≤t
  · have e : 2*t-w=w+2*(2*u) := by omega
    rw [e,positive_majority,show t=w+2*u by omega]
    exact even_transform w u (by norm_num : (1:ℚ)^2=1)
  · let a := 2*t-w
    have e : w=a+2*(2*u) := by dsimp [a];omega
    change _*integral t (((1:Poly)-X)^w*(1+X)^a)=_
    conv_lhs => arg 2;arg 2;lhs;rw [e]
    rw [negative_majority,show t=a+2*u by dsimp [a];omega]
    exact even_transform a u (by norm_num : (-1:ℚ)^2=1)

theorem full_odd (t w u : ℕ) (hw : w≤2*t) (hd : t-w+(w-t)=2*u+1) :
    integral t (((1:Poly)-X)^w*(1+X)^(2*t-w))=0 := by
  by_cases lo : w≤t
  · have e : 2*t-w=w+2*(2*u+1) := by omega
    rw [e,positive_majority,show t=w+(2*u+1) by omega]
    exact odd_transform w u (by norm_num : (1:ℚ)^2=1)
  · let a := 2*t-w
    have e : w=a+2*(2*u+1) := by dsimp [a];omega
    change integral t (((1:Poly)-X)^w*(1+X)^a)=_
    conv_lhs => arg 2;lhs;rw [e]
    rw [negative_majority,show t=a+(2*u+1) by dsimp [a];omega]
    exact odd_transform a u (by norm_num : (-1:ℚ)^2=1)
end MatchingRectangleFloor.EvenRadial
