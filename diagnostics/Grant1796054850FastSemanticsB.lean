import PEqualNP.Defs
namespace TenTariff.BitWeight
open Finset
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
def ones (n z : Nat) := ∑ i ∈ Finset.range n, (z.testBit i).toNat
def table : Array Nat := #[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8]

theorem table_exact : ∀ i : Fin 256, table[i.val]! = ones 8 i.val := by decide +kernel
def bytes : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,z => bytes n z + table[(z >>> (8*n)) % 256]!
theorem block (z b j : Nat) (hj : j < 8) :
    (((z >>> b) % 256).testBit j) = z.testBit (b+j) := by
  change (((z >>> b) % 2^8).testBit j) = z.testBit (b+j)
  rw [Nat.testBit_mod_two_pow]
  simp [hj,Nat.testBit_shiftRight,Nat.add_comm]
theorem exact_count (n z : Nat) : bytes n z = ones (8*n) z := by
  induction n with
  | zero => simp [bytes,ones]
  | succ n ih =>
    let j := (z >>> (8*n)) % 256
    have hj : j < 256 := Nat.mod_lt _ (by decide)
    have e := table_exact ⟨j,hj⟩
    change bytes n z + table[j]! = ones (8*(n+1)) z
    rw [ih,e]
    simp only [ones,Nat.mul_succ,Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show j.testBit i = z.testBit (8*n+i) from block z _ i (Finset.mem_range.mp hi)]
theorem word_count (z : Nat) :
    bytes 30 z = ∑ i : Fin 240, (z.testBit i.val).toNat := by
  rw [exact_count]
  change (∑ i ∈ Finset.range 240, (z.testBit i).toNat) = _
  exact (Fin.sum_univ_eq_sum_range (fun i : Nat => (z.testBit i).toNat) 240).symm
end TenTariff.BitWeight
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
namespace ParallelBytes
def repeatByte : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,b => put b (repeatByte n b)
def swar (n z : Nat) :=
  stage 4 (repeatByte n 15) (stage 2 (repeatByte n 51) (stage 1 (repeatByte n 85) z))
def smallCount (a : Nat) := stage 4 15 (stage 2 51 (stage 1 85 a))
theorem stageBound (k m a : Nat) : stage k m a ≤ 2*m := by
  have h : (a &&& m) ≤ m := Nat.and_le_right
  have h' : ((a >>> k) &&& m) ≤ m := Nat.and_le_right
  unfold stage
  omega
theorem recur (n a u : Nat) (ha : a<2^8) :
    swar (n+1) (put a u) = put (smallCount a) (swar n u) := by
  have h1 : stage 1 85 a < 2^8 := by have := stageBound 1 85 a; omega
  have h2 : stage 2 51 (stage 1 85 a) < 2^8 := by have := stageBound 2 51 (stage 1 85 a); omega
  unfold swar
  rw [repeatByte,repeatByte,repeatByte]
  rw [stage_join a u 85 _ 1 ha (by decide) (by decide) (by decide)]
  rw [stage_join _ _ 51 _ 2 h1 (by decide) (by decide) (by decide)]
  rw [stage_join _ _ 15 _ 4 h2 (by decide) (by decide) (by decide)]
  try rfl
end ParallelBytes
namespace TenTariff.BitWeight
open ParallelBytes Finset
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
theorem small_exact : ∀ i : Fin 256, smallCount i.val = ones 8 i.val := by decide +kernel
theorem small_le : ∀ i : Fin 256, smallCount i.val ≤ 8 := by decide +kernel
def down : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,z => smallCount (z%256) + down n (z/256)
theorem down_le (n z : Nat) : down n z ≤ 8*n := by
  induction n generalizing z with
  | zero => simp [down]
  | succ n ih =>
    have h := small_le ⟨z%256,Nat.mod_lt _ (by decide)⟩
    have t := ih (z/256)
    change smallCount (z%256) ≤ 8 at h
    simp only [down]
    omega
theorem down_exact (n z : Nat) : down n z = ones (8*n) z := by
  induction n generalizing z with
  | zero => simp [down,ones]
  | succ n ih =>
    have e := small_exact ⟨z%256,Nat.mod_lt _ (by decide)⟩
    change smallCount (z%256) = ones 8 (z%256) at e
    rw [down,ih,e]
    unfold ones
    rw [show 8*(n+1)=8+8*n by omega, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have h : j<8 := Finset.mem_range.mp hj
      change ((z % (2^8)).testBit j).toNat = _
      rw [Nat.testBit_mod_two_pow]
      simp [h]
    · apply Finset.sum_congr rfl
      intro j _
      change ((z / (2^8)).testBit j).toNat = _
      rw [Nat.testBit_div_two_pow]
      simp [Nat.add_comm]
theorem swar_down (n z : Nat) (hn : n≤30) : swar n z % 255 = down n z := by
  induction n generalizing z with
  | zero => simp [swar,stage,repeatByte,down]
  | succ n ih =>
    have e : z = put (z%256) (z/256) := by unfold put; omega
    have eqn := recur n (z%256) (z/256) (Nat.mod_lt _ (by decide))
    rw [←e] at eqn
    rw [eqn]
    have h := ih (z/256) (by omega)
    have t := down_le (n+1) z
    simp only [down] at t ⊢
    unfold put
    omega
def fast (z : Nat) : Nat :=
  let z := (z &&& 0x555555555555555555555555555555555555555555555555555555555555) + ((z >>> 1) &&& 0x555555555555555555555555555555555555555555555555555555555555)
  let z := (z &&& 0x333333333333333333333333333333333333333333333333333333333333) + ((z >>> 2) &&& 0x333333333333333333333333333333333333333333333333333333333333)
  let z := (z &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f) + ((z >>> 4) &&& 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)
  z % 255
theorem fast_count (z : Nat) : fast z = ∑ i : Fin 240, (z.testBit i.val).toNat := by
  change swar 30 z % 255 = _
  rw [swar_down 30 z (by decide),down_exact,←exact_count,word_count]
end TenTariff.BitWeight
