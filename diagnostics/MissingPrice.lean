import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9246.DualFees
abbrev V := Fin 5 × Fin 4
def pool : List V := (List.finRange 5).flatMap fun p => (List.finRange 4).map fun h => (p,h)
def bit (w : Nat) (r : V) := w.testBit (4*r.1.val+r.2.val)
def cross (w : Nat) (r : V) := (List.finRange 5).any fun q => decide (q≠r.1) && bit w (q,r.2)
def blank (r : V) (w : Nat) := !((List.finRange 4).any (fun h => bit w (r.1,h)))
def hit (r : V) (w : Nat) := blank r w || (bit w r && cross w r)
def later (r : V) (w : Nat) := bit w r && !(cross w r)
def rest (r : V) (menu : List V) := menu.filter fun t => decide (t.1≠r.1 ∧ t.2≠r.2)
def best : Nat → List V → List Nat → Nat
  | 0,_,ws => ws.length
  | _+1,_,[] => 0
  | k+1,m,w::ws => m.foldr (fun r acc => max acc
      (((w::ws).filter (hit r)).length + best k (rest r m) ((w::ws).filter (later r)))) 0
def fee (r : V) (ws : List Nat) : Nat :=
  (ws.filter (hit r)).length + best 3 (rest r pool) (ws.filter (later r))
def paidBoards : List Nat := [296993,295489,272449,165953,295553,272513,296978,295234,268354,100418,295298,268418,98884,137284,270724,164228,529028,75908,272408,295208,270664,164168,98888,137288,270728,266888,295440,268320,75840,147840,266880]
def prices : List (V × Nat) := [((1,0),2),((1,1),2),((2,0),5),((2,1),4),((2,2),0),((3,0),4),((3,1),5),((3,2),1),((4,0),3),((4,1),3),((4,3),1),((2,2),0)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head4 : fee (1,0) paidBoards ≤ 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head5 : fee (1,1) paidBoards ≤ 2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head8 : fee (2,0) paidBoards ≤ 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head9 : fee (2,1) paidBoards ≤ 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head10 : fee (2,2) paidBoards ≤ 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head12 : fee (3,0) paidBoards ≤ 4 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head13 : fee (3,1) paidBoards ≤ 5 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head14 : fee (3,2) paidBoards ≤ 1 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head16 : fee (4,0) paidBoards ≤ 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head17 : fee (4,1) paidBoards ≤ 3 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem head19 : fee (4,3) paidBoards ≤ 1 := by decide +kernel
theorem deficient : (prices.map Prod.snd).sum < paidBoards.length := by decide
end PEqualNP.Outside.L_meta_9246.DualFees
