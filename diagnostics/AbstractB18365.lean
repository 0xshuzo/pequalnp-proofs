import Mathlib
import PEqualNP.Defs
namespace Abstract18365
open PEqualNP.EdgeOwnership PEqualNP.MetaComplexity.NestedCover
abbrev board := edgeGraph 11 [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
  (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
def U : Finset (Sym2 (Fin 11)) := {s(1,8),s(5,8),s(5,9),s(8,9)}
def K : Finset (Fin 11) := {0,2,4,6,7}
def LL : List Nat := [513,1025,18,258,36,1028,72,136,272,1040,288,544,192,1088,640,768,274,200,800,1573,1809,1729,1332]
def H := board.deleteEdges (↑U : Set (Sym2 (Fin 11)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem covered : ∀ u v : Fin 11, board.Adj u v → s(u,v) ∉ U → u ∈ K ∨ v ∈ K := by decide +kernel
def M' : List (Fin 11 × Fin 11) := [(0,9),(1,4),(2,5),(3,7),(6,10)]
theorem edges : ∀ e ∈ M', board.Adj e.1 e.2 ∧ s(e.1,e.2) ∉ U := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem matching : ∀ S : Finset (Fin 11), (∀ e ∈ M', e.1 ∈ S ∨ e.2 ∈ S) → K.card ≤ S.card := by decide +kernel
theorem minimum : IsMinCover H K := by
  constructor
  · intro u v he
    obtain ⟨g,h⟩ := SimpleGraph.deleteEdges_adj.mp he
    exact covered u v g h
  · intro S cover
    exact matching S (fun e he => cover (SimpleGraph.deleteEdges_adj.mpr (edges e he)))
theorem example_violates :
    IsMinCover H K ∧ 4 ≤ (5:Nat) ∧ U.card ≤ 5 ∧ 5 < 2*U.card ∧ 5-U.card ≤ 4 ∧
    K.card+5 ≤ U.card+6 ∧
    ([800] : List Nat).Pairwise (fun a b => a &&& b=0) ∧
    (∀ m ∈ [800], m ∈ LL ∧ ∀ i : Fin 11, m.testBit i = true → i ∉ K) ∧
    (∃ m ∈ ([800] : List Nat), m.bitIndices.length ≠ 2) ∧
    5-U.card < (([800] : List Nat).map (fun m => (m.bitIndices.length+1)/2)).sum := by
  exact ⟨minimum,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
end Abstract18365
