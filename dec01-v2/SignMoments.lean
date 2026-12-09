import Mathlib
namespace MatchingRectangleFloor.SignMoments
open Finset
def mass (k : ℕ) (f : ℕ → ℝ) := ∑ t∈range (k+1),(k.choose t:ℝ)*f t
def sign (k t : ℕ) : ℝ := (k:ℝ)-2*(t:ℝ)
def part (k t : ℕ) : ℝ := ((k-2*t:ℕ):ℝ)

theorem mass_one (k : ℕ) : mass k (fun _ => 1)=2^k := by
  simp only [mass,mul_one]
  exact_mod_cast Nat.sum_range_choose k

theorem shift_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) (k : ℕ) :
    (∑ i∈range k,f (i+1))+f 0=∑ i∈range (k+1),f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (fun i => f (i+1)),add_right_comm,ih,sum_range_succ]

theorem mass_succ (k : ℕ) (f : ℕ → ℝ) :
    mass (k+1) f = mass k (fun i => f i+f (i+1)) := by
  unfold mass
  rw [←shift_sum (fun i => ((k+1).choose i:ℝ)*f i) (k+1)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,mul_add,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  have switch := shift_sum (fun i => (k.choose i:ℝ)*f i) (k+1)
  rw [sum_range_succ (fun i => (k.choose i:ℝ)*f i) (k+1)] at switch
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),Nat.cast_zero,zero_mul,add_zero] at switch
  linarith only [switch]

theorem variance (k : ℕ) : mass k (fun t => (sign k t)^2) = 2^k*k := by
  induction k with
  | zero => norm_num [mass,sign]
  | succ k ih =>
    rw [mass_succ]
    have alg (t) : sign (k+1) t^2+sign (k+1) (t+1)^2=2*(sign k t)^2+2 := by
      simp only [sign,Nat.cast_add,Nat.cast_one];ring
    simp only [alg]
    have sum : mass k (fun t => 2*(sign k t)^2+2) = 2*mass k (fun t => (sign k t)^2)+2*mass k (fun _ => 1) := by
      simp only [mass,mul_add,sum_add_distrib,mul_sum,mul_one]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    rw [sum,ih,mass_one,pow_succ,Nat.cast_succ];ring

theorem mass_flip (k : ℕ) (f : ℕ → ℝ) :
    mass k (fun t => f (k-t))=mass k f := by
  unfold mass
  apply sum_bij' (fun t _ => k-t) (fun t _ => k-t)
  · intro t ht;apply mem_range.mpr;omega
  · intro t ht;apply mem_range.mpr;omega
  · intro t ht;have := mem_range.mp ht;omega
  · intro t ht;have := mem_range.mp ht;omega
  · intro t ht;rw [Nat.choose_symm (by have := mem_range.mp ht;omega : t≤k)]

theorem third_split (k : ℕ) : mass k (fun t => |sign k t|^3)=
    2*(∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^3) := by
  have formula (t : ℕ) (ht : t≤k) : |sign k t|^3=(part k t)^3+(part k (k-t))^3 := by
    by_cases e : 2*t≤k
    · have c : 0≤sign k t := by dsimp [sign];exact_mod_cast e
      simp only [abs_of_nonneg c,part,Nat.sub_eq_zero_of_le (show k≤2*(k-t) by omega),Nat.cast_zero,zero_pow (by decide : 3≠0),add_zero]
      rw [Nat.cast_sub e];push_cast;rfl
    · have c : sign k t≤0 := by dsimp [sign];have h : (k:ℝ)≤2*(t:ℝ) := by exact_mod_cast (by omega : k≤2*t);linarith
      rw [abs_of_nonpos c]
      simp only [part,Nat.sub_eq_zero_of_le (show k≤2*t by omega),Nat.cast_zero,zero_pow (by decide : 3≠0),zero_add]
      rw [Nat.cast_sub (by omega : 2*(k-t)≤k)]
      push_cast [Nat.cast_sub ht]
      dsimp [sign];ring
  have add : mass k (fun t => |sign k t|^3) = mass k (fun t => (part k t)^3) +
      mass k (fun t => (part k (k-t))^3) := by
    unfold mass
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [formula t (by have := mem_range.mp ht;omega),mul_add]
  rw [add,mass_flip]
  have tail : mass k (fun t => (part k t)^3)=∑ t∈range (k/2+1),(k.choose t:ℝ)*(part k t)^3 := by
    symm
    apply sum_subset (range_mono (by omega))
    intro t ht h
    have z := mem_range.mp ht
    have z' : k/2+1≤t := by simpa using h
    simp [part, Nat.sub_eq_zero_of_le (by omega : k≤2*t)]
  rw [tail]
  ring

theorem jensen (k : ℕ) :
    ((2:ℝ)^k)^2*(k:ℝ)^3 ≤ (mass k (fun t => |sign k t|^3))^2 := by
  let r := Real.sqrt (k:ℝ)
  have rp : 0≤r := Real.sqrt_nonneg _
  have rr : r^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have each (t : ℕ) : 3*r*(sign k t)^2-r^3≤2*|sign k t|^3 := by
    have p := mul_nonneg (sq_nonneg (|sign k t|-r)) (show 0≤2*|sign k t|+r by positivity)
    have a := sq_abs (sign k t)
    nlinarith only [p,congrArg (fun z : ℝ => r*z) a]
  have bound := sum_le_sum (s₁:=range (k+1)) (fun t _ => mul_le_mul_of_nonneg_left (each t) (by positivity : (0:ℝ)≤k.choose t))
  have x (t) : (k.choose t:ℝ)*(3*r*(sign k t)^2-r^3)=3*r*((k.choose t:ℝ)*(sign k t)^2)-r^3*((k.choose t:ℝ)*1) := by ring
  have y (t) : (k.choose t:ℝ)*(2*|sign k t|^3)=2*((k.choose t:ℝ)*|sign k t|^3) := by ring
  simp only [x,y,sum_sub_distrib,←mul_sum] at bound
  change 3*r*mass k (fun t => (sign k t)^2)-r^3*mass k (fun _ => 1)≤2*mass k (fun t => |sign k t|^3) at bound
  rw [mass_one,variance] at bound
  have le : 2^k*r^3 ≤ mass k (fun t => |sign k t|^3) := by
    nlinarith only [bound,congrArg (fun z : ℝ => 2^k*r*z) rr]
  have sq := pow_le_pow_left₀ (show 0≤(2:ℝ)^k*r^3 by positivity) le 2
  rw [←rr]
  nlinarith only [sq]
end MatchingRectangleFloor.SignMoments
