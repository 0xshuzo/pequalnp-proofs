import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace Crown18862
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
def pick6 (a : BitVec 4)  : BitVec 11 :=
  if a = 0 then 323 else if a = 1 then 588 else if a = 2 then 1136 else if a = 3 then 404 else if a = 4 then 673 else if a = 5 then 1162 else 0
def pick7 (a : BitVec 4) (g6 : BitVec 11) : BitVec 11 :=
  if a = 0 then 323 else if a = 1 then 588 else if a = 2 then 1136 else if a = 3 then 404 else if a = 4 then 673 else if a = 5 then 1162 else if a = 6 then g6 else 0
def pick8 (a : BitVec 4) (g6 : BitVec 11) (g7 : BitVec 11) : BitVec 11 :=
  if a = 0 then 323 else if a = 1 then 588 else if a = 2 then 1136 else if a = 3 then 404 else if a = 4 then 673 else if a = 5 then 1162 else if a = 6 then g6 else if a = 7 then g7 else 0
def pick9 (a : BitVec 4) (g6 : BitVec 11) (g7 : BitVec 11) (g8 : BitVec 11) : BitVec 11 :=
  if a = 0 then 323 else if a = 1 then 588 else if a = 2 then 1136 else if a = 3 then 404 else if a = 4 then 673 else if a = 5 then 1162 else if a = 6 then g6 else if a = 7 then g7 else if a = 8 then g8 else 0
def pick10 (a : BitVec 4) (g6 : BitVec 11) (g7 : BitVec 11) (g8 : BitVec 11) (g9 : BitVec 11) : BitVec 11 :=
  if a = 0 then 323 else if a = 1 then 588 else if a = 2 then 1136 else if a = 3 then 404 else if a = 4 then 673 else if a = 5 then 1162 else if a = 6 then g6 else if a = 7 then g7 else if a = 8 then g8 else if a = 9 then g9 else 0
def pick11 (a : BitVec 4) (g6 : BitVec 11) (g7 : BitVec 11) (g8 : BitVec 11) (g9 : BitVec 11) (g10 : BitVec 11) : BitVec 11 :=
  if a = 0 then 323 else if a = 1 then 588 else if a = 2 then 1136 else if a = 3 then 404 else if a = 4 then 673 else if a = 5 then 1162 else if a = 6 then g6 else if a = 7 then g7 else if a = 8 then g8 else if a = 9 then g9 else if a = 10 then g10 else 0
def pick12 (a : BitVec 4) (g6 : BitVec 11) (g7 : BitVec 11) (g8 : BitVec 11) (g9 : BitVec 11) (g10 : BitVec 11) (g11 : BitVec 11) : BitVec 11 :=
  if a = 0 then 323 else if a = 1 then 588 else if a = 2 then 1136 else if a = 3 then 404 else if a = 4 then 673 else if a = 5 then 1162 else if a = 6 then g6 else if a = 7 then g7 else if a = 8 then g8 else if a = 9 then g9 else if a = 10 then g10 else if a = 11 then g11 else 0
def gate (b : Bool) (x y : BitVec 11) := if b then x &&& y else x ||| y
theorem noSeven (a6 b6 : BitVec 4) (d6 : Bool) (a7 b7 : BitVec 4) (d7 : Bool) (a8 b8 : BitVec 4) (d8 : Bool) (a9 b9 : BitVec 4) (d9 : Bool) (a10 b10 : BitVec 4) (d10 : Bool) (a11 b11 : BitVec 4) (d11 : Bool) (a12 b12 : BitVec 4) (d12 : Bool)
    (h6 : a6 ≤ b6) 
    (h7 : a7 ≤ b7) (o7 : b6 ≤ b7)
    (h8 : a8 ≤ b8) (o8 : b7 ≤ b8)
    (h9 : a9 ≤ b9) (o9 : b8 ≤ b9)
    (h10 : a10 ≤ b10) (o10 : b9 ≤ b10)
    (h11 : a11 ≤ b11) (o11 : b10 ≤ b11)
    (h12 : a12 ≤ b12) (o12 : b11 ≤ b12)
    :
    let g6 := gate d6 (pick6 a6 ) (pick6 b6 )
    let g7 := gate d7 (pick7 a7 g6) (pick7 b7 g6)
    let g8 := gate d8 (pick8 a8 g6 g7) (pick8 b8 g6 g7)
    let g9 := gate d9 (pick9 a9 g6 g7 g8) (pick9 b9 g6 g7 g8)
    let g10 := gate d10 (pick10 a10 g6 g7 g8 g9) (pick10 b10 g6 g7 g8 g9)
    let g11 := gate d11 (pick11 a11 g6 g7 g8 g9 g10) (pick11 b11 g6 g7 g8 g9 g10)
    let g12 := gate d12 (pick12 a12 g6 g7 g8 g9 g10 g11) (pick12 b12 g6 g7 g8 g9 g10 g11)
    g12 ≠ 63 := by
  dsimp only [gate,pick6,pick7,pick8,pick9,pick10,pick11,pick12]
  bv_decide
end Crown18862
