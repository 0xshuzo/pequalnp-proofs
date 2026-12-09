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
theorem adjacent_central (u : ℕ) :
    (u+1)*(2*u+1).choose u=(2*u+1)*(2*u).choose u := by
  have h₁ := choose_factorials (2*u) u (by omega)
  have h₂ := choose_factorials (2*u+1) u (by omega)
  rw [show 2*u-u=u by omega] at h₁
  rw [show 2*u+1-u=u+1 by omega,Nat.factorial_succ u,Nat.factorial_succ (2*u)] at h₂
  apply Nat.eq_of_mul_eq_mul_right (show 0 < u.factorial*u.factorial by positivity)
  calc
    _ = (2*u+1)*(2*u).factorial := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h₂
    _ = _ := by rw [←h₁];ring

theorem double_central (u : ℕ) :
    (2*(u+1)).choose (u+1)=2*(2*u+1).choose u := by
  have symm : (2*u+1).choose (u+1)=(2*u+1).choose u := by
    simpa only [show 2*u+1-u=u+1 by omega] using Nat.choose_symm (by omega : u≤2*u+1)
  rw [show 2*(u+1)=(2*u+1)+1 by omega, Nat.choose_succ_succ,symm]
  omega


theorem fair_even (u : ℕ) : (2*u+1)*((2*u).choose u)^2 ≤ 16^u := by
  induction u with
  | zero => decide
  | succ u ih =>
    let A := (2*u).choose u
    let B := (2*u+1).choose u
    have ratio : (u+1)*B=(2*u+1)*A := adjacent_central u
    change (2*u+1)*A^2 ≤ 16^u at ih
    rw [double_central,pow_succ]
    apply Nat.le_of_mul_le_mul_left (a:=(u+1)^2) _ (by positivity)
    change (u+1)^2*((2*(u+1)+1)*(2*B)^2) ≤ (u+1)^2*(16^u*16)
    calc
      _ = 4*(2*u+3)*(((u+1)*B)^2) := by ring
      _ = (4*(2*u+3)*(2*u+1))*((2*u+1)*A^2) := by rw [ratio];ring
      _ ≤ (4*(2*u+3)*(2*u+1))*16^u := Nat.mul_le_mul_left _ ih
      _ ≤ _ := by nlinarith only [Nat.zero_le (16^u)]

/-- Squared maximum-atom estimate for a fair binomial block, including n=0. -/
theorem fair_atom (n j : ℕ) : (n+1)*(n.choose j)^2 ≤ 4^n := by
  have middle := Nat.choose_le_middle j n
  have mono : (n+1)*(n.choose j)^2 ≤ (n+1)*(n.choose (n/2))^2 := by gcongr
  apply mono.trans
  let u := n/2
  change (n+1)*(n.choose u)^2 ≤ 4^n
  have et : (4:ℕ)^(2*u)=16^u := by rw [pow_mul];norm_num
  have par : n=2*u ∨ n=2*u+1 := by dsimp [u];omega
  rcases par with e|e
  · rw [e,et];exact fair_even u
  · rw [e,pow_succ,et]
    have h := fair_even (u+1)
    rw [double_central,pow_succ] at h
    nlinarith only [h,Nat.zero_le (((2*u+1).choose u)^2)]
end MatchingRectangleFloor.HarmonicLayers
