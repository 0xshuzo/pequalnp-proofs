import Mathlib
namespace FiveBoard
open Finset
abbrev F := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev V := Fin 31
abbrev D := Fin 15
def rows : Array Nat := #[1141899472,136315297,272630594,545261188,1090522376,33561105,67122210,134244420,268488840,536977680,1073955360,427073,854146,1708292,3416584,6833168,13666336,27332672,54665344,109330688,218661376,437322752,874645504,1749291008,1351098369,554713091,1109426182,71368717,142737434,285474868,570949736]
def N : Matrix V V F := fun p l => if (rows[p.val]!).testBit l.val then 0 else 1
def tableB : Array Nat := #[0x49249008249,0x49248041248,0x49240209241,0x49201049209,0x49008249049,0x48041248248,0x40209241241,0x1049209209,0x8249049049,0x41248248249,0x9241241249,0x49209209248,0x49049049241,0x48248249209,0x41241249049,0x9209248249,0x49049241249,0x48249209249,0x41249049249,0x9248249249,0x49241249249,0x49209249249,0x49049249249,0x48249249249,0x41249249248,0x9249249240,0x49249249201,0x49249249008,0x49249248041,0x49249240209,0x49249201049]
def B : Matrix (Fin 31) (Fin 15) F := fun i j => (((tableB[i.val]! >>> (3*j.val)) % 8 : Nat) : F)
def tableC : Array Nat := #[0x4c02486408b200000000001,0x191004c1513800000000008,0xc880260a89c000000000040,0xd20016c2489400000000200,0x12302128041b400000001000,0x24100261020200000008000,0x120801308101000000040000,0xb0006a4893200000200000,0x58003524499000001000000,0xa10230c3442800008000000,0xa21020c4243600040000000,0x828220cb24a600200000000,0xc1122103282601000000000,0x9b90348c524408000000000,0x4980490c811640000000000]
def C : Matrix (Fin 15) (Fin 31) F := fun i j => (((tableC[i.val]! >>> (3*j.val)) % 8 : Nat) : F)
def tableL : Array Nat := #[0x9a89a309321,0xe3922724449,0x9b650883413,0x123109823244,0xa1854459201,0xe2292509023,0x903149112e3,0x5c8940c970b,0x122064698301,0x608ca2d32c3,0x63649219614,0x5224164b09c,0x1082039184dc,0x10a0242026c1,0x4b85b65c90a]
def L : Matrix (Fin 15) (Fin 31) F := fun i j => (((tableL[i.val]! >>> (3*j.val)) % 8 : Nat) : F)
def tableR : Array Nat := #[0x1,0x8,0x40,0x200,0x1000,0x8000,0x40000,0x200000,0x1000000,0x8000000,0x40000000,0x200000000,0x1000000000,0x8000000000,0x40000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def R : Matrix (Fin 31) (Fin 15) F := fun i j => (((tableR[i.val]! >>> (3*j.val)) % 8 : Nat) : F)
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
theorem bc : B * C = N := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel
theorem lb : L * B = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel
theorem cr : C * R = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel
theorem rankBoard : N.rank = 15 := by
  have lo : 15 ≤ B.rank := by
    have z := Matrix.rank_mul_le_right L B
    rw [lb,Matrix.rank_one,Fintype.card_fin] at z; exact z
  have up : B.rank ≤ 15 := by
    calc B.rank = Module.finrank F (LinearMap.range B.mulVecLin) := rfl
         _ ≤ Module.finrank F (D → F) := LinearMap.finrank_range_le _
         _ = 15 := by rw [Module.finrank_pi,Fintype.card_fin]
  have bot : B = N * R := by rw [←bc,Matrix.mul_assoc,cr,Matrix.mul_one]
  have down : B.rank ≤ N.rank := by rw [bot]; exact Matrix.rank_mul_le_left _ _
  have top : N.rank ≤ B.rank := by rw [←bc]; exact Matrix.rank_mul_le_left _ _
  omega
end FiveBoard
