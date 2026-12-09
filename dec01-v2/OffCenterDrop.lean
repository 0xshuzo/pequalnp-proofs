import Mathlib
namespace MatchingRectangleFloor.HarmonicLayers
open Finset

/-- The omitted square board has an integer radial kernel; division by
(k−t)! gives the version normalized to value 1 at overlap t. -/
def weight (k t s : ℕ) : ℤ :=
  (-1 : ℤ)^(t-s) * ((t-s).factorial : ℤ) * ((k-2*t+s).factorial : ℤ)

theorem recurrence (k t s : ℕ) (hs : s<t) :
    ((t-s : ℕ) : ℤ)*weight k t (s+1) + ((k-2*t+s+1 : ℕ) : ℤ)*weight k t s=0 := by
  have ht : t-s=(t-(s+1))+1 := by omega
  have hn : k-2*t+(s+1)=k-2*t+s+1 := by omega
  unfold weight
  rw [ht,hn,pow_succ,Nat.factorial_succ (t-(s+1)),Nat.factorial_succ (k-2*t+s)]
  push_cast
  ring

theorem choose_factorials (n r : ℕ) (h : r≤n) :
    n.choose r*r.factorial*(n-r).factorial=n.factorial := by
  exact Nat.choose_mul_factorial_mul_factorial h

theorem cancel_weight (k t s : ℕ) (ht : 2*t≤k) (hs : s≤t) :
    ((k-t).choose (t-s) : ℤ)*weight k t s =
      (-1 : ℤ)^(t-s)*((k-t).factorial : ℤ) := by
  have h : t-s≤k-t := by omega
  have e := choose_factorials (k-t) (t-s) h
  have sub : (k-t)-(t-s)=k-2*t+s := by omega
  rw [sub] at e
  have z : ((k-t).choose (t-s) : ℤ)*((t-s).factorial : ℤ)*((k-2*t+s).factorial : ℤ)=
      ((k-t).factorial : ℤ) := by exact_mod_cast e
  unfold weight
  rw [←z]
  ring

theorem middle (k : ℕ) : 2^k ≤ (k+1)*k.choose (k/2) := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _j ∈ range (k+1), k.choose (k/2) := by
      apply sum_le_sum
      intro j _
      exact Nat.choose_le_middle j k
    _ = _ := by simp

/-- All finite scalar estimates required to turn the area inequality at the
middle layer into the explicit bound 2^k ≤ L (k+1)^4. -/
theorem middle_area (k L : ℕ) (a d : ℚ)
    (normal : a=(↑(k-2*(k/2)+1 : ℕ) : ℚ)/↑(k-k/2+1 : ℕ))
    (dim : d=a*(k.choose (k/2) : ℚ))
    (area : ((k+1 : ℕ) : ℚ)*((k+1-k/2 : ℕ) : ℚ)*a^2*d ≤
      (L : ℚ)*((k/2+1 : ℕ) : ℚ)^2) :
    2^k ≤ L*(k+1)^4 := by
  let m := ((k+1 : ℕ) : ℚ)
  let b := ((k/2+1 : ℕ) : ℚ)
  let q := ((k+1-k/2 : ℕ) : ℚ)
  let c := (k.choose (k/2) : ℚ)
  have bq : b ≤ q := by dsimp [b,q]; exact_mod_cast (by omega : k/2+1 ≤ k+1-k/2)
  have bm : b ≤ m := by dsimp [b,m]; exact_mod_cast (by omega : k/2+1 ≤ k+1)
  have qm : q ≤ m := by dsimp [q,m]; exact_mod_cast (by omega : k+1-k/2 ≤ k+1)
  have bp : 0 < b := by dsimp [b];positivity
  have qp : 0 < q := bp.trans_le bq
  have mp : 0 < m := bp.trans_le bm
  have qual : (k-k/2+1)=k+1-k/2 := by omega
  rw [qual] at normal
  change a=_/q at normal
  have equ := (eq_div_iff (ne_of_gt qp)).mp normal
  have aq : 1 ≤ a*q := by rw [equ];exact_mod_cast (by omega : 1≤k-2*(k/2)+1)
  have ap : 0 < a := by by_contra! h;nlinarith [mul_nonpos_of_nonpos_of_nonneg h qp.le]
  have am : 1 ≤ a*m := aq.trans (mul_le_mul_of_nonneg_left qm ap.le)
  have cp : 0 ≤ c := by dsimp [c];positivity
  have dp : 0 ≤ d := by rw [dim];exact mul_nonneg ap.le cp
  have bb : b^2 ≤ m*q := by simpa [pow_two] using mul_le_mul bm bq bp.le mp.le
  have loc : a^2*d ≤ L := by
    change m*q*a^2*d ≤ (L:ℚ)*b^2 at area
    have scaled : b^2*(a^2*d) ≤ b^2*(L:ℚ) := by
      nlinarith only [area,mul_le_mul_of_nonneg_right bb (mul_nonneg (sq_nonneg a) dp)]
    exact le_of_mul_le_mul_left scaled (sq_pos_of_pos bp)
  have cube : 1 ≤ (a*m)^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr am) (by positivity : 0≤(a*m)^2+(a*m)+1)]
  have d' : d=a*c := dim
  rw [d'] at loc
  have weighted := mul_le_mul_of_nonneg_right loc (by positivity : (0:ℚ) ≤ m^3)
  have cc := mul_le_mul_of_nonneg_right cube cp
  have cL : c ≤ (L:ℚ)*m^3 := by nlinarith only [weighted,cc]
  have cen : (2:ℚ)^k ≤ m*c := by dsimp [m,c];exact_mod_cast middle k
  have H := cen.trans (mul_le_mul_of_nonneg_left cL mp.le)
  have result : (2:ℚ)^k ≤ (L:ℚ)*m^4 := by nlinarith only [H]
  dsimp [m] at result
  exact_mod_cast result

theorem alternating (t : ℕ) : (∑ i∈range (t+1),(-1 : ℤ)^(t-i)*((t+1).choose i : ℤ))=1 := by
  have e := add_pow (1 : ℤ) (-1) (t+1)
  rw [sum_range_succ] at e
  simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero _),
    one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self,Nat.cast_one,mul_one] at e
  have sign (i : ℕ) (hi : i∈range (t+1)) :
      (-1 : ℤ)^(t+1-i) = -((-1 : ℤ)^(t-i)) := by
    have := mem_range.mp hi
    rw [show t+1-i=(t-i)+1 by omega,pow_succ];ring
  have flip : (∑ i∈range (t+1),(-1 : ℤ)^(t+1-i)*((t+1).choose i : ℤ)) =
      -(∑ i∈range (t+1),(-1 : ℤ)^(t-i)*((t+1).choose i : ℤ)) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [sign i hi];ring
  linarith

theorem row_mass (k t : ℕ) (ht : 2*t≤k) :
    (∑ s∈range (t+1),((t+1).choose s : ℤ)*((k-t).choose (t-s) : ℤ)*weight k t s) =
    ((k-t).factorial : ℤ) := by
  have point (s : ℕ) (hs : s∈range (t+1)) :
      ((t+1).choose s : ℤ)*((k-t).choose (t-s) : ℤ)*weight k t s =
       ((k-t).factorial : ℤ)*((-1 : ℤ)^(t-s)*((t+1).choose s : ℤ)) := by
    rw [mul_assoc,cancel_weight k t s ht (by have := mem_range.mp hs;omega)]
    ring
  rw [sum_congr rfl point,←mul_sum,alternating,mul_one]

end MatchingRectangleFloor.HarmonicLayers
namespace MatchingRectangleFloor.HarmonicLayers

theorem choose_step (m t : ℕ) (ht : t < m) :
    m.choose (t+1)*(t+1)=m.choose t*(m-t) := by
  have e := choose_factorials m (t+1) ht
  have f := choose_factorials m t ht.le
  have n : m-t=(m-(t+1))+1 := by omega
  rw [Nat.factorial_succ t] at e
  rw [n,Nat.factorial_succ] at f
  apply Nat.eq_of_mul_eq_mul_right (show 0<t.factorial*(m-(t+1)).factorial by positivity)
  calc
    _ = m.factorial := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e
    _ = _ := by simpa only [n,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using f.symm

end MatchingRectangleFloor.HarmonicLayers
namespace MatchingRectangleFloor.HarmonicLayers

theorem binomial_drop (k i : ℕ) (hi : i<k/2) :
    k*(k.choose (k/2-i)) ≤ k*(k.choose (k/2-(i+1)))+4*(i+1)*(k.choose (k/2)) := by
  let v := k/2-i
  let n := k-v+1
  let A := (k.choose v : ℤ)
  let B := (k.choose (v-1) : ℤ)
  let C := (k.choose (k/2) : ℤ)
  have hv : 0<v := by dsimp [v];omega
  have e := choose_step k (v-1) (by dsimp [v];omega)
  rw [show v-1+1=v by omega, show k-(v-1)=n by dsimp [v,n];omega] at e
  have eq : A*(v:ℤ)=B*(n:ℤ) := by exact_mod_cast e
  have nv : (v:ℤ)≤(n:ℤ) := by exact_mod_cast (by dsimp [n,v];omega : v≤n)
  have np : (0:ℤ)<n := by dsimp [n];positivity
  have an : (0:ℤ)≤A := by dsimp [A];positivity
  have ac : A≤C := by exact_mod_cast Nat.choose_le_middle v k
  have ab : B≤A := by
    apply le_of_mul_le_mul_left (a:=(n:ℤ)) _ np
    nlinarith only [eq,mul_le_mul_of_nonneg_left nv an]
  have kn : (k:ℤ)≤2*(n:ℤ) := by exact_mod_cast (by dsimp [n,v];omega : k≤2*n)
  have diff : (n:ℤ)-(v:ℤ)≤2*((i:ℤ)+1) := by
    have e : n≤v+2*(i+1) := by dsimp [n,v];omega
    omega
  have p := mul_le_mul_of_nonneg_right kn (sub_nonneg.mpr ab)
  have q := mul_le_mul_of_nonneg_right diff an
  have s := mul_le_mul_of_nonneg_left ac (by positivity : (0:ℤ)≤4*(i+1))
  rw [show k/2-(i+1)=v-1 by dsimp [v];omega]
  have concl : (k:ℤ)*A≤(k:ℤ)*B+4*((i:ℤ)+1)*C := by nlinarith only [eq,p,q,s]
  exact_mod_cast concl

theorem binomial_step_sum (k s : ℕ) (hs : s≤k/2) :
    k*k.choose (k/2) ≤ k*k.choose (k/2-s)+4*s^2*k.choose (k/2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have prev := ih (by omega)
    have step := binomial_drop k s hs
    nlinarith only [prev,step,Nat.zero_le (s*k.choose (k/2))]

theorem near_middle (k s : ℕ) (pos : 0<k) (hs : s≤k/2) (small : 16*s^2≤k) :
    3*k.choose (k/2)≤4*k.choose (k/2-s) := by
  have eq := binomial_step_sum k s hs
  have scale := Nat.mul_le_mul_right (k.choose (k/2)) small
  apply Nat.le_of_mul_le_mul_left (a:=k) _ pos
  nlinarith only [eq,scale]

end MatchingRectangleFloor.HarmonicLayers
