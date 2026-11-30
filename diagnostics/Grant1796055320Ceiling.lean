import PEqualNP.Defs
namespace Ceiling8949
open Finset
def M (i j : Fin 6) : Bool := (([11,22,44,24,48,33] : List Nat).getD i.val 0).testBit j.val
def E := (univ : Finset (Fin 6 × Fin 6)).filter fun e => M e.1 e.2
def RowSet : Finset (Fin 12) := univ.filter fun x => x.val < 6
def G : SimpleGraph (Fin 12) := SimpleGraph.fromRel fun x y =>
  x.val<6 ∧ 6≤y.val ∧ (([11,22,44,24,48,33] : List Nat).getD x.val 0).testBit (y.val-6)=true
instance : DecidableRel G.Adj := by unfold G; infer_instance
def outside (x : Fin 12) := (G.neighborFinset x) \ RowSet
def need (x : Fin 12) := (outside x).card + if ∃y∈RowSet,G.Adj x y then 1 else 0
theorem geom : E.card=15 ∧ RowSet.card=6 ∧ (∀i : Fin 6,(i,i)∈E) ∧
    ∀ i j a b : Fin 6, i≠j → a≠b → ¬((i,a)∈E ∧ (i,b)∈E ∧ (j,a)∈E ∧ (j,b)∈E) := by decide +kernel
theorem local_possible :
    (∀ x y,G.Adj x y → x∈RowSet ∨ y∈RowSet) ∧ RowSet.card≤8 ∧
    (∀ x, need x + RowSet.card ≤ 2+8) ∧
    (8≤RowSet.card+1 → ∀ x y,3≤(outside x).card → 3≤(outside y).card → x=y) := by decide +kernel

-- One private tangent for each hub remains outside Y. Only the one-hub case
-- needs the row-degree limit; with two or more hubs, six columns suffice.
theorem tangentSizes (h y : Nat) (t : h+y≤6) (none : h=0 → y=0) (one : h=1 → y≤2) :
    y+6≤h+8 := by by_cases a : h=0 <;> by_cases b : h=1 <;> omega

theorem gap : 12+8 < E.card+RowSet.card := by decide
end Ceiling8949
