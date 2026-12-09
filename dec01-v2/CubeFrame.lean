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

namespace MatchingRectangleFloor.SignMoments
open Finset
theorem shift_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (k : ℕ) :
    (∑ i∈range k,f (i+1))+f 0=∑ i∈range (k+1),f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (fun i => f (i+1)),add_right_comm,ih,←sum_range_succ f (k+1)]
end MatchingRectangleFloor.SignMoments
namespace MatchingRectangleFloor.Alternating
open Finset
abbrev Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

instance instCube : ∀ n, Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd Bool (Cube n) _ (instCube n)

def pol : (n : ℕ) → Cube n → ℚ
  | 0,_ => 1
  | n+1,x => (if x.1 then -1 else 1)*pol n x.2

def dist : (n : ℕ) → Cube n → Cube n → ℕ
  | 0,_,_ => 0
  | n+1,x,y => dist n x.2 y.2 + if x.1=y.1 then 0 else 1

theorem sq_pol (n : ℕ) (x : Cube n) : pol n x*pol n x=1 := by
  induction n with
  | zero => norm_num [pol,dist]
  | succ n ih =>
    dsimp only [pol]
    cases x.1 <;> simp [ih,mul_mul_mul_comm]

theorem dist_pol (n : ℕ) (x y : Cube n) : (-1:ℚ)^(dist n x y)=pol n x*pol n y := by
  induction n with
  | zero => norm_num [pol,dist]
  | succ n ih =>
    simp only [dist,pol,pow_add,ih]
    cases x.1 <;> cases y.1 <;> simp <;> ring

theorem mass_step (n : ℕ) (f : ℕ → ℚ) :
    (∑ i∈range (n+2),((n+1).choose i:ℚ)*f i)=
       ∑ i∈range (n+1),(n.choose i:ℚ)*(f i+f (i+1)) := by
  rw [←SignMoments.shift_sum (fun i => ((n+1).choose i:ℚ)*f i) (n+1)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,mul_add,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  have switch := SignMoments.shift_sum (fun i => (n.choose i:ℚ)*f i) (n+1)
  rw [sum_range_succ (fun i => (n.choose i:ℚ)*f i) (n+1)] at switch
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero,zero_mul,add_zero] at switch
  linarith only [switch]


end MatchingRectangleFloor.Alternating
namespace MatchingRectangleFloor.WalshCube
open Finset EvenRadial
def sweep : List Bool → (ℕ→ℚ) → ℕ → ℚ
  | [],f,r => f r
  | b::s,f,r => sweep s f r+(if b then -1 else 1)*sweep s f (r+1)

def left : List Bool → ℕ
  | [] => 0
  | b::s => left s + if b then 0 else 1

theorem congr_range (s : List Bool) (f g : ℕ→ℚ) (r : ℕ)
    (eq : ∀ i, r ≤ i → i ≤ r+s.length → f i=g i) : sweep s f r=sweep s g r := by
  induction s generalizing r with
  | nil => exact eq r (by omega) (by simp)
  | cons b s ih =>
    simp only [List.length_cons] at eq
    simp only [sweep]
    rw [ih r (fun i a h => eq i a (by omega)),ih (r+1) (fun i a h => eq i (by omega) (by omega))]

theorem difference (s : List Bool) (f : ℕ→ℚ) (r : ℕ) :
    sweep s (fun j => f j-f (j+1)) r=sweep s f r-sweep s f (r+1) := by
  induction s generalizing r with
  | nil => rfl
  | cons b s ih => simp only [sweep,ih];ring

theorem reduce (s : List Bool) (d r : ℕ) :
    sweep s (kernel (d+s.length+r)) r =
      sweep (List.replicate (left s) false) (kernel (d+left s+r)) r := by
  induction s generalizing d r with
  | nil => rfl
  | cons b s ih =>
    cases b
    · simp only [sweep,left,Bool.false_eq_true,if_false,List.length_cons,List.replicate_succ]
      change sweep s (kernel (d+(s.length+1)+r)) r+1*sweep s (kernel (d+(s.length+1)+r)) (r+1)=
        sweep (List.replicate (left s) false) (kernel (d+(left s+1)+r)) r+
        1*sweep (List.replicate (left s) false) (kernel (d+(left s+1)+r)) (r+1)
      have a := ih (d+1) r
      have z := ih d (r+1)
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using congrArg₂ (fun x y : ℚ => x+1*y) a z
    · simp only [sweep,left,if_true,Nat.add_zero,List.length_cons]
      rw [neg_one_mul,←sub_eq_add_neg,←difference]
      exact (congr_range s _ _ r (fun i _ h => by
        rw [show d+(s.length+1)+r=(d+s.length+r)+1 by omega]
        exact kernel_contract _ _ (by omega))).trans (ih d r)

theorem binomial (m : ℕ) (f : ℕ→ℚ) (r : ℕ) :
    sweep (List.replicate m false) f r=∑i∈range (m+1),(m.choose i:ℚ)*f (r+i) := by
  induction m generalizing r with
  | zero => simp [sweep]
  | succ m ih =>
    rw [List.replicate_succ,sweep,ih,ih,MatchingRectangleFloor.Alternating.mass_step]
    simp only [Bool.false_eq_true,if_false,one_mul,mul_add,sum_add_distrib]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem central (s : List Bool) :
    sweep s (kernel s.length) 0=(∑j∈range (left s+1),(-1:ℚ)^j)/((left s:ℚ)+1) := by
  have a := reduce s 0 0
  simp only [zero_add,add_zero] at a
  rw [a,binomial,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have pos : (0:ℚ)<(left s).choose i := by exact_mod_cast Nat.choose_pos (by have := mem_range.mp hi;omega)
  simp only [zero_add,kernel]
  field_simp

def character : (s : List Bool) → MatchingRectangleFloor.Alternating.Cube s.length → ℚ
  | [],_ => 1
  | b::s,x => (if b && x.1 then -1 else 1)*character s x.2

open MatchingRectangleFloor.Alternating

theorem cube_transform (s : List Bool) (f : ℕ→ℚ) (r : ℕ) (x : Cube s.length) :
    (∑y : Cube s.length,character s y*f (r+dist s.length x y))=character s x*sweep s f r := by
  induction s generalizing r with
  | nil => simp [Cube,Alternating.dist,character,sweep]
  | cons b s ih =>
    change (∑y : Bool × Cube s.length,_)=_
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [character,List.length_cons,Alternating.dist,sweep]
    have add (y : Cube s.length) : r+(Alternating.dist s.length x.2 y+1)=r+1+Alternating.dist s.length x.2 y := by omega
    cases h : x.1 <;> cases b <;>
      simp only [h,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,Bool.and_false,Bool.false_and,
        Bool.true_and,Bool.and_true,one_mul,neg_one_mul,neg_mul,sum_neg_distrib,add_zero,add,ih] <;> ring

theorem diagonalize (s : List Bool) (x : Cube s.length) :
    (∑y : Cube s.length,character s y*kernel s.length (dist s.length x y))=
      character s x*((∑j∈range (left s+1),(-1:ℚ)^j)/((left s:ℚ)+1)) := by
  simpa only [zero_add,central] using cube_transform s (kernel s.length) 0 x
end MatchingRectangleFloor.WalshCube
namespace MatchingRectangleFloor.WalshFrame
open Finset Alternating WalshCube EvenRadial

def chi : (n : ℕ) → Cube n → Cube n → ℚ
  | 0,_,_ => 1
  | n+1,a,x => (if a.1 && x.1 then -1 else 1)*chi n a.2 x.2

def gap : (n : ℕ) → Cube n → ℕ
  | 0,_ => 0
  | n+1,a => gap n a.2+if a.1 then 0 else 1
def make : (s : List Bool) → Cube s.length
  | [] => ()
  | b::s => (b,make s)

theorem surj (n : ℕ) (a : Cube n) : ∃ s,(⟨s.length,make s⟩ : Sigma Cube)=⟨n,a⟩ := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih a.2
    let cons : Sigma Cube → Sigma Cube := fun z => ⟨z.1+1,(a.1,z.2)⟩
    exact ⟨a.1::s,congrArg cons h⟩

theorem at_make (s : List Bool) (x : Cube s.length) : chi s.length (make s) x=character s x := by
  induction s with
  | nil => rfl
  | cons b s ih => exact congrArg (fun y : ℚ => (if b && x.1 then -1 else 1)*y) (ih x.2)

theorem gap_make (s : List Bool) : gap s.length (make s)=left s := by
  induction s with
  | nil => rfl
  | cons b s ih => change gap s.length (make s)+_=left s+_;rw [ih]

def eig (m : ℕ) : ℚ := (∑i∈range (m+1),(-1:ℚ)^i)/((m:ℚ)+1)
def cell (n : ℕ) (x y : Cube n) := kernel n (Alternating.dist n x y)

theorem diag (n : ℕ) (a x : Cube n) :
    (∑y : Cube n,chi n a y*cell n x y)=chi n a x*eig (gap n a) := by
  let prop := fun z : Sigma Cube => ∀w : Cube z.1,(∑y : Cube z.1,chi z.1 z.2 y*cell z.1 w y)=chi z.1 z.2 w*eig (gap z.1 z.2)
  have all (s : List Bool) : prop ⟨s.length,make s⟩ := by
    intro w
    change (∑y : Cube s.length,chi s.length (make s) y*cell s.length w y)=chi s.length (make s) w*eig (gap s.length (make s))
    simpa only [at_make,gap_make,cell,eig] using diagonalize s w
  obtain ⟨s,h⟩ := surj n a
  have h' : prop ⟨n,a⟩ := Eq.mp (congrArg prop h) (all s)
  exact h' x

theorem orth (n : ℕ) (x y : Cube n) :
    (∑a : Cube n,chi n a x*chi n a y) = if x=y then (2:ℚ)^n else 0 := by
  classical
  induction n with
  | zero => simp [Cube,chi]
  | succ n ih =>
    rcases x with ⟨b,x⟩;rcases y with ⟨d,y⟩
    change (∑a : Bool × Cube n,chi (n+1) a (b,x)*chi (n+1) a (d,y))=_
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    cases b <;> cases d <;>
      simp [chi,ih,Prod.mk.injEq,neg_mul,mul_neg,sum_neg_distrib,pow_succ] <;>
      split_ifs <;> ring

theorem phase (n : ℕ) (a x : Cube n) : chi n a x=1 ∨ chi n a x= -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rcases ih a.2 x.2 with h|h <;> cases b : (a.1 && x.1) <;> simp [chi,h,b]

theorem alt_sum (u : ℕ) : (∑i∈range (2*u),(-1:ℚ)^i)=0 := by
  induction u with
  | zero => simp
  | succ u ih => rw [show 2*(u+1)=(2*u+1)+1 by omega,sum_range_succ,sum_range_succ,ih,pow_succ];ring

theorem even_eig (u : ℕ) : eig (2*u)=1/((2*u:ℕ)+1:ℚ) := by
  rw [eig,sum_range_succ,alt_sum,pow_mul];norm_num

theorem odd_eig (u : ℕ) : eig (2*u+1)=0 := by
  rw [eig,show 2*u+1+1=2*(u+1) by omega,alt_sum,zero_div]

theorem price (m : ℕ) : 0≤eig m ∧ eig m≤1 ∧ (m≠0 → 3*eig m≤1) := by
  let u := m/2
  obtain e | e : m=2*u ∨ m=2*u+1 := by dsimp only [u];omega
  · rw [e,even_eig]
    have h : (0:ℚ)<(2*u:ℕ)+1 := by positivity
    refine ⟨by positivity,(div_le_iff₀ h).mpr (by push_cast;positivity),?_⟩
    intro non
    have u1 : 1≤u := by omega
    have z : (1:ℚ)≤u := by exact_mod_cast u1
    rw [mul_one_div,div_le_iff₀ h]
    push_cast;linarith
  · simp [e,odd_eig]

def top : (n : ℕ) → Cube n
  | 0 => ()
  | n+1 => (true,top n)
theorem top_iff (n : ℕ) (a : Cube n) : gap n a=0 ↔ a=top n := by
  induction n with
  | zero => simp [gap,top,Cube]
  | succ n ih =>
    rcases a with ⟨b,a⟩
    cases b <;> simp [gap,top,ih,Prod.mk.injEq]
end MatchingRectangleFloor.WalshFrame
