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

namespace EightFrames
open FiveBoard
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def modMatrix (w : Array Nat) : Matrix D D F :=
  fun i j => (((w[i.val]! >>> (3*j.val)) % 8 : Nat) : F)
def sampled (v : Array Nat) : Matrix D D F := fun i j => B (Fin.ofNat 31 (v[i.val]!)) j
def usable (m n a b : Matrix D D F) (x y : Nat) :=
  let i := Fin.ofNat 15 x
  let j := Fin.ofNat 15 y
  ((n*a) j i != 0) && ((m*b) i j != 0)
def valid (p q x y : Array Nat) (t : List (Nat × Nat)) : Prop :=
  sampled p * modMatrix x = 1 ∧ sampled q * modMatrix y = 1 ∧
    t.all (fun e => usable (sampled p) (sampled q) (modMatrix x) (modMatrix y) e.1 e.2) = true
instance (p q x y : Array Nat) (t : List (Nat × Nat)) : Decidable (valid p q x y t) := by unfold valid; infer_instance
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
theorem cyclic : ∀ i j : Fin 31, N (i+1) (j+1)=N i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
def p0 : Array Nat := #[2,4,7,8,9,15,17,18,20,22,23,24,27,28,29]
def q0 : Array Nat := #[1,3,5,6,10,11,12,13,14,16,19,21,25,26,30]
def x0 : Array Nat := #[0x1094d108b91b,0x4b652220094,0x984e351c124,0x8b8d9504091,0x14222242843,0x1048208001,0x40100000,0x1096d188b91b,0x1224dc8480d8,0xc0724821823,0x100900821024,0xc0718821823,0xc06e0821823,0x1240548db048,0x119603923101]
def y0 : Array Nat := #[0xa48516cb4cc,0x408148e0209,0xc85144e3699,0x210618502a2,0xa2049808483,0x139130d90cc,0xc951c49a6a1,0x11310c3218c3,0xe06204436d0,0xd28924d1609,0x11012325b8a2,0x1024082c291b,0xd021c2a26a1,0x4a45c0a2024,0x586c3818312]
def t0 : List (Nat × Nat) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,14),(1,1),(1,12),(1,13),(2,0),(3,0),(4,1),(5,1),(6,1),(7,2),(8,0),(9,0),(10,0),(11,0),(12,1),(13,0),(14,0)]
theorem frame0 : valid p0 q0 x0 y0 t0 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · decide +kernel
def p1 : Array Nat := #[1,2,3,6,8,10,11,16,17,22,23,24,25,26,0]
def q1 : Array Nat := #[4,5,7,9,12,13,14,15,18,19,20,21,27,28,0]
def x1 : Array Nat := #[0x10288381c112,0x1244e008c419,0xd9848423903,0xdb21c05a403,0xc14620e450b,0x8800000,0x44000000,0xdc88c50b811,0x461b4c8420,0xe221b09b503,0xdb44365320a,0x9832048231c,0x982c048231c,0xdb28269320a,0x12310a60c819]
def y1 : Array Nat := #[0x8b2045248ca,0xa19236884e3,0x205065081a,0x10602003602,0x84994c4201,0xdc4d02634d3,0x110113643202,0x814120488e3,0xa10e26c94e2,0x9981100a2e1,0x9965100a2e1,0xe46894a1088,0x2388c851012,0x18443102403,0x208d4481804]
def t1 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,11),(0,12),(1,1),(2,1),(3,2),(4,1),(4,10),(4,13),(5,2),(5,0),(6,1),(7,1),(8,1),(9,1),(10,0),(11,0),(12,2),(13,0)]
theorem frame1 : valid p1 q1 x1 y1 t1 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · decide +kernel
def p2 : Array Nat := #[1,3,5,6,8,9,11,13,19,20,21,23,24,30,0]
def q2 : Array Nat := #[2,4,7,10,12,14,15,16,17,18,22,25,26,28,0]
def x2 : Array Nat := #[0x640904900,0x4a4c10e4800,0x5185206291b,0x521804008,0x522920196db,0xe36a4690908,0x400201240,0x5990b4a3262,0x11c51b90b252,0xc3450690010,0xc3418690010,0x5804b700682,0xc3258690010,0xc28188d1250,0x1140818ca903]
def y2 : Array Nat := #[0x9220a8cc623,0x5248231121c,0x591208582e1,0x648c4723204,0x1b2612a20e2,0x40800000,0xa364309960a,0x11b70385b811,0x4069b6940c9,0xe484c298612,0xc9653923898,0x844220014d0,0x98230d08cb,0xd189c3136c4,0x10871b0d16c3]
def t2 : List (Nat × Nat) := [(0,6),(0,10),(0,12),(1,6),(1,0),(1,1),(1,2),(1,5),(1,7),(1,9),(1,11),(1,13),(2,1),(2,4),(3,0),(4,0),(4,8),(5,1),(5,3),(6,1),(7,1),(8,0),(9,0),(10,1),(11,0),(12,0),(13,0)]
theorem frame2 : valid p2 q2 x2 y2 t2 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · decide +kernel
def p3 : Array Nat := #[2,3,4,8,10,13,15,17,18,19,21,22,23,24,0]
def q3 : Array Nat := #[1,5,6,7,9,11,12,14,16,20,26,27,29,30,0]
def x3 : Array Nat := #[0xd341940b453,0x109408489500,0x482a0809221,0x848606c0640,0x1929008b293,0xdc52040245b,0x1000800000,0xdb41840b453,0x1218c821c80c,0x4a518819519,0x1086402916e1,0x1084802916e1,0x10c6802916e1,0x5a29488b293,0x149180a28da]
def y3 : Array Nat := #[0x1246c4313650,0x884c2a22a4,0x5065a0520d3,0x511080d4654,0x218132498cb,0x130a1059519,0x194a030c20a,0xb25b8e42a2,0x886932110d3,0x584d92cc20a,0x884c2812518,0x4a44429b859,0xb2644e3819,0x11c040899519,0x230d0114690]
def t3 : List (Nat × Nat) := [(0,0),(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,11),(0,12),(1,1),(1,2),(1,13),(2,4),(2,9),(2,10),(3,4),(4,0),(5,1),(6,0),(7,0),(8,0),(9,0),(10,1),(11,0),(12,0),(13,0)]
theorem frame3 : valid p3 q3 x3 y3 t3 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · decide +kernel
def p4 : Array Nat := #[1,3,9,13,14,15,19,20,22,24,25,26,28,30,0]
def q4 : Array Nat := #[2,4,5,6,7,8,10,11,12,16,17,18,21,29,0]
def x4 : Array Nat := #[0xb9096822c8,0xcc4a444c85b,0x938840e4802,0x1941b4c3698,0xa16916212d2,0x180806400c,0x20300009121,0x816d2901512,0xd2280089123,0x1a523303658,0x5961c4c8851,0x1a522503658,0x224245036a0,0x146128814d0,0x882a34626a2]
def y4 : Array Nat := #[0x122812e4314,0x240d989490a,0x5881a822094,0x52290680309,0x1093223130d2,0x1c004120,0x1c8c4689859,0x908a2d821b,0x11b911520863,0x405022646c4,0x10310c119,0x110c108021,0x122044832c0,0x208a185c903,0x1016128914a2]
def t4 : List (Nat × Nat) := [(0,0),(0,3),(0,6),(0,7),(0,9),(0,10),(0,13),(1,0),(1,11),(2,0),(2,1),(2,2),(2,4),(2,5),(3,0),(3,8),(3,12),(4,0),(5,0),(6,0),(7,0),(8,1),(9,0),(10,0),(11,2),(12,0),(13,0)]
theorem frame4 : valid p4 q4 x4 y4 t4 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · decide +kernel
def p5 : Array Nat := #[1,3,5,7,8,10,12,14,15,16,22,24,25,28,0]
def q5 : Array Nat := #[2,4,6,9,11,13,17,18,19,20,23,27,29,30,0]
def x5 : Array Nat := #[0x10c31c6d4923,0x21691418241,0xd0710018892,0xb714418904,0xc930c4248da,0x60000000,0x100889260241,0xc51c710904,0x1028410c8224,0x1018080e4024,0x606a06c828a,0xd05042048da,0x11c8c21034a1,0x109050698124,0x1147042808e3]
def y5 : Array Nat := #[0x9c4986628c2,0x1098538dc659,0x1098cb89465a,0x8081209b090,0xc30cc30c463,0x5852350951c,0x40100000,0x122241298009,0x642e22d1513,0xe0200424444,0x498988016c2,0x120411424484,0xe0308424444,0x10310c0cc463,0x81092293099]
def t5 : List (Nat × Nat) := [(0,0),(0,3),(1,3),(1,2),(1,6),(1,7),(1,9),(1,10),(1,11),(1,12),(1,13),(2,0),(2,1),(2,4),(2,5),(3,0),(4,2),(5,2),(6,0),(7,0),(8,0),(8,8),(9,0),(10,2),(11,0),(12,6),(13,4)]
theorem frame5 : valid p5 q5 x5 y5 t5 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · decide +kernel
def p6 : Array Nat := #[3,4,5,6,10,11,16,17,18,20,21,22,26,30,0]
def q6 : Array Nat := #[1,2,7,8,9,12,13,14,15,23,24,27,28,29,0]
def x6 : Array Nat := #[0x340b4a164b,0x10308c063918,0x4362320b09c,0x20848702492,0x2a0109209,0x200100000,0x26626c4522,0x100910721289,0xb8e320288c,0x26a224184c,0x264224184c,0x248224184c,0x484c2492,0x428d9688703,0x808044000]
def y6 : Array Nat := #[0x81c4d0694,0x4308101000,0x1182884934da,0x1242c0803009,0x1180dc862001,0x420049969c,0x64800661851,0x806882cb320,0x508c069a693,0x496dc4d268b,0x1b28c88850a,0x507144d2852,0xd441c62100a,0xd47082914e3,0x1092000a4644]
def t6 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(0,9),(0,10),(1,2),(1,0),(1,13),(2,13),(3,0),(3,11),(4,0),(4,6),(4,7),(5,1),(6,0),(7,1),(7,12),(8,0),(9,0),(10,2),(11,1),(12,1),(13,0)]
theorem frame6 : valid p6 q6 x6 y6 t6 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · decide +kernel
def p7 : Array Nat := #[1,5,6,10,14,15,16,18,21,22,26,27,28,30,0]
def q7 : Array Nat := #[2,3,4,7,8,9,11,12,13,19,20,23,25,29,0]
def x7 : Array Nat := #[0x519048c94c3,0x582d88a0024,0x404c18d48d9,0xc21911c6a1,0x60310920260,0x8100000,0x894a069825c,0xdc051324441,0xd888170c110,0xd086040c908,0x9869860c8d0,0x9869160c8d0,0x142410e06a2,0x101648250494,0x108859240908]
def y7 : Array Nat := #[0xa428471c202,0x829008d951b,0x4b3086e0450,0x1000446098d2,0x410966425b,0x11c0a0414423,0x10924980c0a1,0x210242c0912,0x122064488718,0x13097030a1,0x101881308803,0xcb4524d2921,0x10097030a1,0x4820966429b,0x4c30a2a34c9]
def t7 : List (Nat × Nat) := [(0,0),(0,2),(0,5),(0,8),(1,0),(1,1),(1,3),(1,4),(1,6),(1,7),(1,9),(1,10),(1,11),(1,12),(2,0),(2,13),(3,0),(4,6),(5,0),(6,0),(7,0),(8,1),(9,3),(10,0),(11,0),(12,0),(13,2)]
theorem frame7 : valid p7 q7 x7 y7 t7 := by
  refine ⟨?_,?_,?_⟩
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · ext i j; revert j; fin_cases i <;> decide +kernel
  · decide +kernel
end EightFrames
