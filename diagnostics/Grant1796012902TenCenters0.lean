import PEqualNP.Defs

namespace Grant9792.TenCenters
abbrev Left := Fin 6
abbrev Right := Fin 11
/-- The six degree-four left vertices have original labels 5,6,7,8,11,12.
Right labels are shifted down by thirteen. -/
def N (i : Left) : Finset Right :=
  ([{0,2,3,7},{1,3,4,8},{2,4,5,9},{3,5,6,10},{0,6,8,9},{1,7,9,10}]
    : List (Finset Right)).getD i.val ∅
def reach (L : Finset Left) : Finset Right := L.biUnion N

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem expansion : ∀ L : Finset Left, L.Nonempty → L.card+2≤(reach L).card := by
  decide +kernel

/-- Any ten independent degree-four centers must all be right vertices. -/
theorem ten (L : Finset Left) (R : Finset Right)
    (indep : Disjoint (reach L) R) (size : 10≤L.card+R.card) : L=∅ := by
  by_contra ne
  have good := expansion L (Finset.nonempty_iff_ne_empty.mpr ne)
  have fits : ((reach L)∪R).card≤11 := by
    have h := Finset.card_le_card (Finset.subset_univ ((reach L)∪R))
    simpa using h
  rw [Finset.card_union_of_disjoint indep] at fits
  omega

end Grant9792.TenCenters
