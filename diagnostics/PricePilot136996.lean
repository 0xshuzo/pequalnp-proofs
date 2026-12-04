import PEqualNP.Defs
namespace PEqualNP.Outside.Dual136996
abbrev V := Fin 10
abbrev R := Fin 14
abbrev C := Fin 18
abbrev M := Fin 16
def board : C → Nat := ![100,104,135,138,149,152,165,168,263,277,280,326,330,515,529,545,578,608]
def index : V → R → Fin 5 := ![![0,1,4,4,4,4,4,4,4,4,4,4,4,4],![4,4,0,1,4,4,4,4,4,4,4,4,4,4],![4,4,4,4,0,1,4,4,4,4,4,4,4,4],![0,4,4,4,1,4,2,4,4,4,4,4,4,4],![4,4,0,4,4,4,4,1,2,4,4,4,4,4],![4,4,4,0,4,4,4,1,4,2,4,4,4,4],![4,0,4,4,4,4,4,4,1,4,2,4,4,4],![4,4,4,4,4,4,4,4,4,4,0,1,2,4],![4,4,4,4,4,4,4,4,4,0,4,1,4,2],![4,4,4,4,4,0,1,4,4,4,4,4,2,3]]
def tag (v : V) (m : M) (r : R) : Bool := m.val.testBit ((index v r).val) && decide (index v r < 4)
def present (j : C) (v : V) : Bool := (board j).testBit v.val
structure Tile where
 v : V
 m : M
 used : C → Bool
def tileHit (q : Tile) (j : C) (r : R) := q.used j && tag q.v q.m r
structure Price where
 w : C → R → ℤ
 b : V → ℤ
 d : ℤ
 total : ℤ
 need : Finset V
def rowCost (p : Price) (v : V) (m : M) (j : C) := ∑ r, if tag v m r then p.w j r else 0
def cap (p : Price) (v : V) (m : M) :=
 ∑ j : C, if present j v then 0 else max 0 (rowCost p v m j)
def Local (p : Price) : Prop := 0 < p.d ∧ (∀ v, 0 ≤ p.b v) ∧
 p.total = (∑ j, ∑ r, p.w j r) ∧
 ∀ v m, (v ∉ p.need ∨ m=15) → cap p v m + p.b v ≤ p.d
def demand (S : Finset V) (v : V) : ℤ := if v ∈ S then 1 else 2
def ValidAt (p : Price) (S : Finset V) : Prop := p.need ⊆ S ∧
 19*p.d < p.total + ∑ v, p.b v * demand S v
def countTile {k} (Q : Fin k → Tile) (v : V) : ℤ := ∑ i, if (Q i).v=v then 1 else 0
def p2 : Price := ⟨![![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,20,-20,20,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0]],![0,0,0,0,0,0,0,0,0,0],1,20,{2,9}⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem check2 : Local p2 := by unfold Local; decide +kernel
end PEqualNP.Outside.Dual136996
