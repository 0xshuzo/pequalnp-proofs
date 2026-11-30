import PEqualNP.Defs
namespace PhaseCut
def dbl (w z : Nat) := z ||| (z <<< w)
theorem dbl_bit {m x i : Nat} (hx : x < 2 ^ m) (hi : i < 2 * m) :
    (dbl m x).testBit i = x.testBit (i % m) := by
  change (x ||| x <<< m).testBit i = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i < m
  · rw [Nat.mod_eq_of_lt h]; simp [show ¬ m ≤ i by omega]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show i - m < m by omega),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [show m ≤ i by omega]
theorem dbl_lt {m x : Nat} (hx : x < 2 ^ m) : dbl m x < 2 ^ (2 * m) := by
  change x ||| x <<< m < _
  refine Nat.or_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  rw [Nat.shiftLeft_eq, two_mul, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hx (by positivity)
def stripe : Nat → Nat → Nat
  | 0, _ => 0
  | n+1,k => let w:=2^n
             if k=n then (2^w-1) <<< w else dbl w (stripe n k)
theorem stripe_lt (d k : Nat) : stripe d k < 2^(2^d) := by
  induction d with
  | zero => simp [stripe]
  | succ d ih =>
    simp only [stripe,pow_succ]
    split
    · rw [Nat.shiftLeft_eq, Nat.mul_two, pow_add]
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      have h : 0 < 2^(2^d) := by positivity
      omega
    · simpa only [Nat.mul_comm 2] using dbl_lt ih
theorem stripe_bit {d k i : Nat} (hk : k<d) (hi : i<2^d) :
    (stripe d k).testBit i = i.testBit k := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    have top : i < 2 * 2^d := by simpa [pow_succ,Nat.mul_comm] using hi
    by_cases eq : k=d
    · subst k
      simp only [stripe,if_pos rfl,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      by_cases high : 2^d ≤ i
      · let lo:=i-2^d
        have hlo : lo < 2^d := by dsimp [lo]; omega
        have rep : i=2^d+lo := by dsimp [lo]; omega
        have bit : i.testBit d = true := by
          rw [rep,Nat.testBit_eq_decide_div_mod_eq]
          have hd : (2^d+lo)/2^d=1 := by
            rw [add_comm,Nat.add_div_right _ (by positivity),Nat.div_eq_of_lt hlo]
          simp [hd]
        simp [high,show i-2^d<2^d by omega,bit]
      · simp [high,Nat.testBit_lt_two_pow (show i<2^d by omega)]
    · have kd : k<d := by omega
      simp only [stripe,if_neg eq]
      rw [dbl_bit (stripe_lt _ _) top,ih kd (Nat.mod_lt _ (by positivity)),Nat.testBit_mod_two_pow]
      simp [kd]
end PhaseCut
