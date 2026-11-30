import PEqualNP.Defs
namespace ParallelBytes
def put (a u : Nat) := 2^8*u+a
def stage (k m z : Nat) := (z &&& m) + ((z >>> k) &&& m)
theorem masked (a u m M k : Nat) (ha : a<2^8) (hm : m<2^8) (hk : k≤8)
    (small : m<2^(8-k)) :
    ((put a u >>> k) &&& put m M) = put ((a >>> k) &&& m) ((u >>> k) &&& M) := by
  have hsmall : (a >>> k) &&& m < 2^8 := lt_of_le_of_lt Nat.and_le_right hm
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [put,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hm,Nat.testBit_two_pow_mul_add _ hsmall]
  by_cases h : j<8
  · by_cases e : k+j<8
    · simp [h,e,Nat.testBit_shiftRight,Nat.testBit_and]
    · have z : m.testBit j=false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h,e,z,Nat.testBit_shiftRight,Nat.testBit_and]
  · have e : ¬ k+j<8 := by omega
    have w : k+j-8=k+(j-8) := by omega
    simp [h,e,w,Nat.testBit_shiftRight,Nat.testBit_and]
theorem stage_join (a u m M k : Nat) (ha : a<2^8) (hm : m<2^8) (hk : k≤8) (sm : m<2^(8-k)) :
    stage k (put m M) (put a u) = put (stage k m a) (stage k M u) := by
  have unshifted := masked a u m M 0 ha hm (by decide) (by simpa using hm)
  simp only [Nat.shiftRight_zero] at unshifted
  unfold stage
  rw [unshifted,masked a u m M k ha hm hk sm]
  simp only [put]
  omega
end ParallelBytes
