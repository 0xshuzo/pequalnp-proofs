import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33605.Padding

theorem room (n q a b L k : Nat) (hn : n ≤ L) (hq : q ≤ L) (ha : a ≤ L) (hb : b ≤ L) :
    let cellBits := 16*n*n
    let amplification := a+q+n+1
    let t := (cellBits + amplification + b + 1)^k
    let d := 6*k+2
    let ell := 2^(d*(q+1)) * (L+2)^d
    ((n/2+1) * 2^q) * t ≤ ell := by
  dsimp only
  have word : 16*n*n + (a+q+n+1) + b + 1 ≤ (L+2)^6 := by
    have z2 : n*n ≤ L*L := Nat.mul_le_mul hn hn
    calc
      _ ≤ 16*(L*L) + 4*L+2 := by rw [Nat.mul_assoc 16]; omega
      _ ≤ (L+2)^6 := by
        nlinarith [Nat.zero_le (L^3), Nat.zero_le (L^4), Nat.zero_le (L^5), Nat.zero_le (L^6)]
  have work : (16*n*n + (a+q+n+1) + b + 1)^k ≤ (L+2)^(6*k) := by
    simpa only [Nat.pow_mul] using Nat.pow_le_pow_left word k
  have steps : n/2+1 ≤ L+2 := by omega
  have exp : q ≤ (6*k+2)*(q+1) := by nlinarith [Nat.zero_le (k*q)]
  have branches : 2^q ≤ 2^((6*k+2)*(q+1)) := Nat.pow_le_pow_right (by decide) exp
  calc
    _ ≤ ((L+2)*2^((6*k+2)*(q+1))) * (L+2)^(6*k) :=
      Nat.mul_le_mul (Nat.mul_le_mul steps branches) work
    _ = 2^((6*k+2)*(q+1)) * (L+2)^(6*k+1) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

end PEqualNP.Outside.L_meta_33605.Padding
