import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Amplify

theorem shrink (B N Q : Nat) (h : 4*Q*B ≤ N) :
    4*(Q*Q)*(3*B^2*N) ≤ N^3 := by
  calc
    _ ≤ (4*Q*B)^2*N := by nlinarith [Nat.zero_le (Q^2*B^2*N)]
    _ ≤ N^2*N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

theorem amplifier (bad size : Nat → Nat) (seed : 8*bad 0 ≤ size 0)
    (step : ∀ k, bad (k+1) ≤ 3*(bad k)^2*size k)
    (cube : ∀ k, size (k+1) = (size k)^3) :
    ∀ k, 4*2^(2^k)*bad k ≤ size k := by
  intro k
  induction k with
  | zero => simpa using seed
  | succ k ih =>
    have powStep : 2^(2^(k+1)) = (2^(2^k))*(2^(2^k)) := by
      rw [pow_succ (2:Nat) k, Nat.mul_two, pow_add]
    rw [cube k,powStep]
    exact (Nat.mul_le_mul_left _ (step k)).trans (shrink _ _ _ ih)

theorem depth (a : Nat) (ha : 1 ≤ a) :
    a ≤ 2^(a.log2+1) ∧ 3^(a.log2+1) ≤ 4*a^2 := by
  have hlo := Nat.log2_self_le (by omega : a ≠ 0)
  have hhi := Nat.lt_pow_succ_log_self Nat.one_lt_two a
  rw [← Nat.log2_eq_log_two] at hhi
  constructor
  · omega
  · calc
      _ ≤ 4^(a.log2+1) := Nat.pow_le_pow_left (by decide : 3≤4) _
      _ = (2^(a.log2+1))^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ (2*a)^2 := Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
      _ = _ := by ring

theorem confident (N good bad a k : Nat) (partition : good+bad=N)
    (depthBound : a≤2^k) (inv : 4*2^(2^k)*bad≤N) :
    (2^a-1)*N ≤ 2^a*good := by
  have powBound : 2^a ≤ (2:Nat)^(2^k) :=
    Nat.pow_le_pow_right (by decide) depthBound
  have badBound : 2^a*bad ≤ N := by
    calc
      _ ≤ 2^(2^k)*bad := Nat.mul_le_mul_right _ powBound
      _ ≤ 4*2^(2^k)*bad := by nlinarith [Nat.zero_le (2^(2^k)*bad)]
      _ ≤ N := inv
  have hp : 1 ≤ (2:Nat)^a := Nat.one_le_pow _ _ (by decide)
  have eq : (2^a-1)*N + N = 2^a*N := by
    rw [← Nat.succ_mul, Nat.sub_add_cancel hp]
  have scaled : 2^a*N = 2^a*good + 2^a*bad := by rw [← partition,Nat.mul_add]
  omega

end PEqualNP.Outside.L_meta_32577.Amplify
