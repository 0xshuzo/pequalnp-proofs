import Mathlib

namespace MatchingRectangleFloor

private theorem polynomial_le_exponential (d : ℕ) (large : 64 ≤ d) :
    (2560*d)*(2560*d) ≤ 2^d := by
  induction d, large using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have grow : (d+1)*(d+1) ≤ 2*(d*d) := by
      nlinarith [Nat.mul_le_mul_right d (show 3 ≤ d by omega)]
    calc
      (2560*(d+1))*(2560*(d+1)) = 2560^2*((d+1)*(d+1)) := by ring
      _ ≤ 2560^2*(2*(d*d)) := Nat.mul_le_mul_left _ grow
      _ = ((2560*d)*(2560*d))*2 := by ring
      _ ≤ (2^d)*2 := Nat.mul_le_mul_right _ ih
      _ = 2^(d+1) := (pow_succ 2 d).symm

/-- A numerical feasible point for the public square and corruption bounds.
This does not purport to construct a matching-game partition. -/
theorem scalar_feasible (d : ℕ) (hd : 64 ≤ d) :
    let m := 1280*(d + Nat.log 2 (d+1))
    m*m ≤ 2^d ∧ m ≤ 3400*d+13000 ∧
      2^(m/16/80) ≤ 540*2^d*(2*(m/16)+1) := by
  let k := Nat.log 2 (d+1)
  change (1280*(d+k))*(1280*(d+k)) ≤ 2^d ∧ 1280*(d+k) ≤ 3400*d+13000 ∧ _
  have grid : 2^k ≤ d+1 := Nat.pow_log_le_self _ (by omega)
  have tiny : k < 2^k := Nat.lt_two_pow_self
  have size : 1280*(d+k) ≤ 2560*d := by omega
  refine ⟨(Nat.mul_le_mul size size).trans (polynomial_le_exponential d hd), by omega, ?_⟩
  change 2^(1280*(d+k)/16/80) ≤ 540*2^d*(2*(1280*(d+k)/16)+1)
  rw [show 1280*(d+k)/16/80 = d+k by omega, pow_add]
  calc
    2^d*2^k ≤ 2^d*(540*(2*(1280*(d+k)/16)+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end MatchingRectangleFloor
