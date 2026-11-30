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
