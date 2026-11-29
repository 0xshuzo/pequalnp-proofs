import Mathlib
import PEqualNP.Defs
namespace Plane17162
open Finset PEqualNP.TopForm
def rows : List ℕ := [523, 1046, 2092, 4184, 177, 354, 708, 1416, 2832, 5664, 3137, 6274, 4357]
def cell (p j : Fin 13) : Bool := (rows.getD p.val 0).testBit j.val
abbrev G : SimpleGraph (Fin 26) := SimpleGraph.fromRel fun p j =>
  p.val<13 ∧ 13≤j.val ∧ (rows.getD p.val 0).testBit (j.val-13)=true
instance : DecidableRel G.Adj := by unfold G; infer_instance
def nearby (v : Fin 26) : Finset (Fin 26) := ([{13,14,16,22},{14,15,17,23},{15,16,18,24},{16,17,19,25},{13,17,18,20},{14,18,19,21},{15,19,20,22},{16,20,21,23},{17,21,22,24},{18,22,23,25},{13,19,23,24},{14,20,24,25},{13,15,21,25},{0,4,10,12},{0,1,5,11},{1,2,6,12},{0,2,3,7},{1,3,4,8},{2,4,5,9},{3,5,6,10},{4,6,7,11},{5,7,8,12},{0,6,8,9},{1,7,9,10},{2,8,10,11},{3,9,11,12}] : List (Finset (Fin 26))).getD v.val ∅
def hubs (v : Fin 26) : Finset (Fin 26) := ([{0,4,10,12},{0,1,5,11},{1,2,6,12},{0,2,3,7},{1,3,4,8},{2,4,5,9},{3,5,6,10},{4,6,7,11},{5,7,8,12},{0,6,8,9},{1,7,9,10},{2,8,10,11},{3,9,11,12},{13,14,16,22},{14,15,17,23},{15,16,18,24},{16,17,19,25},{13,17,18,20},{14,18,19,21},{15,19,20,22},{16,20,21,23},{17,21,22,24},{18,22,23,25},{13,19,23,24},{14,20,24,25},{13,15,21,25}] : List (Finset (Fin 26))).getD v.val ∅
def marks (v : Fin 26) : Finset (Fin 26) := ([{13,15,16,18,19,20,21,22,24},{14,16,17,19,20,21,22,23,25},{13,15,17,18,20,21,22,23,24},{14,16,18,19,21,22,23,24,25},{13,15,17,19,20,22,23,24,25},{13,14,16,18,20,21,23,24,25},{13,14,15,17,19,21,22,24,25},{13,14,15,16,18,20,22,23,25},{13,14,15,16,17,19,21,23,24},{14,15,16,17,18,20,22,24,25},{13,15,16,17,18,19,21,23,25},{13,14,16,17,18,19,20,22,24},{14,15,17,18,19,20,21,23,25},{0,2,4,5,6,7,8,10,11},{1,3,5,6,7,8,9,11,12},{0,2,4,6,7,8,9,10,12},{0,1,3,5,7,8,9,10,11},{1,2,4,6,8,9,10,11,12},{0,2,3,5,7,9,10,11,12},{0,1,3,4,6,8,10,11,12},{0,1,2,4,5,7,9,11,12},{0,1,2,3,5,6,8,10,12},{0,1,2,3,4,6,7,9,11},{1,2,3,4,5,7,8,10,12},{0,2,3,4,5,6,8,9,11},{1,3,4,5,6,7,9,10,12}] : List (Finset (Fin 26))).getD v.val ∅
def side (s : Bool) : Finset (Fin 26) := univ.filter fun v => decide (v.val<13)=s
def onLeft (v : Fin 26) : Bool := decide (v.val<13)
def port (v t : Fin 26) : Fin 26 :=
  if t≠v then ⟨(t.val+13)%26, Nat.mod_lt _ (by decide)⟩
  else if v.val<13 then ⟨13+((v.val+1)%13),by have := Nat.mod_lt (v.val+1) (by decide : 0<13);omega⟩
  else ⟨(v.val+12)%13,by have := Nat.mod_lt (v.val+12) (by decide : 0<13);omega⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem sides : ∀ s : Bool,(side s).card=13 ∧ side (!s)=(side s)ᶜ ∧
    (∀ x∈side s,onLeft x=s) ∧ (∀ x y,G.Adj x y → (x∈side s ↔ y∉side s)) := by decide +kernel
theorem graphs : NoFourCycle G ∧ (∀v,2≤G.degree v) ∧
    (∀x y : Fin 26,y∈nearby x ↔ G.Adj x y) := by decide +kernel
theorem pairs : ∀ x y : Fin 26,onLeft x=onLeft y → x≠y → 7≤(nearby x ∪ nearby y).card := by decide +kernel
theorem triples : ∀ x y z : Fin 26,onLeft x=onLeft y → onLeft x=onLeft z →
    x≠y → x≠z → y≠z → 9≤(nearby x ∪ nearby y ∪ nearby z).card := by decide +kernel
theorem pencils : ∀ v, v∈hubs v ∧ (hubs v).card=4 ∧ (marks v).card=9 ∧
    Disjoint (side (onLeft v)) (marks v) ∧ hubs v ⊆ side (onLeft v) ∧
    (∀ y∈marks v,∃t∈hubs v,G.Adj y t) ∧
    (∀ t∈hubs v,G.Adj t (port v t)) ∧
    (∀ p∈hubs v,∀t∈hubs v,G.Adj t (port v p) → t=p) ∧ (∀p∈hubs v,port v p∉marks v) := by decide +kernel
end Plane17162
