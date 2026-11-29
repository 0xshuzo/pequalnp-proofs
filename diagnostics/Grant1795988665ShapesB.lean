import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17751
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover
abbrev board := edgeGraph 11 [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
  (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
noncomputable abbrev ns (C : Circuit) := orN board C \ lam board C
noncomputable abbrev price (C : Circuit) := 2*(centreless board C).card + (junk board C).card + (ns C).card
noncomputable abbrev rems (C : Circuit) := Ustar board C
noncomputable abbrev spare (C : Circuit) := price C - (rems C).card
noncomputable abbrev H (C : Circuit) := board.deleteEdges (↑(rems C) : Set (Sym2 (Fin 11)))
theorem findMin (C : Circuit) : ∃ K, IsMinCover (H C) K := by
  classical
  let P (t : ℕ) := ∃ K : Finset (Fin 11), (H C).IsVertexCover ↑K ∧ K.card=t
  have hex : ∃ t, P t := by
    refine ⟨_, Finset.univ, ?_, rfl⟩
    intro a b _
    exact Or.inl (Finset.mem_univ a)
  obtain ⟨K,hK,hCard⟩ := Nat.find_spec hex
  refine ⟨K,hK, fun X hX => ?_⟩
  rw [hCard]
  exact Nat.find_min' hex ⟨X,hX,rfl⟩

abbrev pairs : List (Fin 11 × Fin 11) := [(0, 9), (0, 10), (1, 4), (1, 8), (2, 5), (2, 10), (3, 6), (3, 7), (4, 8), (4, 10), (5, 8), (5, 9), (6, 7), (6, 10), (7, 9), (8, 9)]
def misses (K : Finset (Fin 11)) : Finset (Sym2 (Fin 11)) :=
  ((pairs.filter fun p => p.1 ∉ K ∧ p.2 ∉ K).map fun p => s(p.1,p.2)).toFinset
def special : List (Finset (Sym2 (Fin 11))) :=
  [{s(0,9),s(1,4),s(3,6)}, {s(1,4),s(2,5),s(6,7)},
   {s(1,4),s(2,5),s(3,7)}, {s(1,4),s(2,5),s(3,6)}]
theorem pairsValid : ∀ p ∈ pairs, board.Adj p.1 p.2 := by decide +kernel
theorem missesSub {K : Finset (Fin 11)} {U : Finset (Sym2 (Fin 11))}
    (cover : (board.deleteEdges (↑U : Set _)).IsVertexCover (↑K : Set _)) : misses K ⊆ U := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  obtain ⟨list,neg⟩ := List.mem_filter.mp hp
  have omittedPins : p.1∉K ∧ p.2∉K := of_decide_eq_true neg
  by_contra bad
  have adj : (board.deleteEdges (↑U : Set _)).Adj p.1 p.2 :=
    SimpleGraph.deleteEdges_adj.mpr ⟨pairsValid p list,bad⟩
  exact (cover adj).elim omittedPins.1 omittedPins.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coverCases : ∀ K : Finset (Fin 11), K.card ≤ 4 → (misses K).card ≤ 3 →
    (misses K).card = 3 ∧ misses K ∈ special := by decide +kernel
theorem constrained (C : Circuit) (small : C.size≤21) (j : (junk board C).card = 2)
    (u : (rems C).card = 3)
    (ledger : 16 + (tops board C \ centreless board C).card + 2*(centreless board C).card +
      (junk board C).card + (ns C).card ≤ C.size+(rems C).card+1)
    (minCap : ∀ K : Finset (Fin 11), IsMinCover (H C) K →
      K.card ≤ (tops board C \ centreless board C).card)
    (upper : C.size ≤ 20 ∧ 2 ≤ 2*(centreless board C).card+(ns C).card ∨
      3 ≤ 2*(centreless board C).card+(ns C).card) : rems C ∈ special := by
  obtain ⟨K,hK⟩ := findMin C
  have k := minCap K hK
  have sub : misses K ⊆ rems C := missesSub hK.1
  obtain ⟨exactly,which⟩ := coverCases K (by rcases upper with h|h <;> omega)
    (le_trans (Finset.card_le_card sub) u.le)
  have eq : misses K = rems C := Finset.eq_of_subset_of_card_le sub (by omega)
  exact eq ▸ which
end PEqualNP.Outside.L_meta_17751
