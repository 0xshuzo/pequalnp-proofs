import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_81230 :
  (∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) (x4 : Finset (Fin x1)) (x5 : (Fin x1 → Bool) → Bool), (∀ (x6 x7 : Fin x1), x3.Adj x6 x7 → x6 ∉ x4) → (∃ (x7 : Fin x1) (x8 : Fin x1), x3.Adj x7 x8) → (∀ (x8 : Fin x1 → Bool), x5 x8 = Bool.true ↔ (∃ x9 ∈ x4, x8 x9 = Bool.true) ∨ ∃ (x9 : Fin x1) (x10 : Fin x1), x3.Adj x9 x10 ∧ x8 x9 = Bool.true ∧ x8 x10 = Bool.true) → PEqualNP.MetaComplexity.HasCircuitSize x1 x5 x2 → ∃ (x10 : ℕ), x10 + x4.card ≤ x2 ∧ ∃ (x11 : (Fin x1 → Bool) → Bool), PEqualNP.MetaComplexity.HasCircuitSize x1 x11 x10 ∧ ∀ (x12 : Fin x1 → Bool), x11 x12 = Bool.true ↔ ∃ (x13 : Fin x1) (x14 : Fin x1), x3.Adj x13 x14 ∧ x12 x13 = Bool.true ∧ x12 x14 = Bool.true) → (∀ (x1 x2 x3 : ℕ) (x4 : SimpleGraph (Fin x1)) (x6 : Fin x1) (x7 : (Fin x1 → Bool) → Bool), (∀ (x8 : Fin x1), (x4.neighborSet x8).ncard = (0 : ℕ) ∨ (x4.neighborSet x8).ncard = (3 : ℕ)) → (x4.neighborSet x6).ncard = (3 : ℕ) → (∀ (x9 : Fin x1) (x10 : x4.Walk x9 x9), x10.IsCycle → (7 : ℕ) ≤ x10.length) → (∀ (x13 : Fin x1 → Bool), x7 x13 = Bool.true ↔ ∃ (x14 : Fin x1) (x15 : Fin x1), (x4.deleteEdges (x4.incidenceSet x6)).Adj x14 x15 ∧ x13 x14 = Bool.true ∧ x13 x15 = Bool.true) → (∀ (x14 : Finset (Fin x1)), (∀ (x15 x16 : Fin x1), (x4.deleteEdges (x4.incidenceSet x6)).Adj x15 x16 → x15 ∈ x14 ∨ x16 ∈ x14) → x2 ≤ x14.card) → PEqualNP.MetaComplexity.HasCircuitSize x1 x7 x3 → (x4.deleteEdges (x4.incidenceSet x6)).edgeSet.ncard + x2 ≤ x3 + (1 : ℕ)) → (∀ (x1 x2 x3 : ℕ) (x4 : SimpleGraph (Fin x1)) (x5 : Finset (Fin x1)) (x6 : Fin x1) (x7 : (Fin x1 → Bool) → Bool), (∀ x8 ∉ x5, (x4.neighborSet x8).ncard = (3 : ℕ)) → (∀ (x9 : Fin x1) (x10 : x4.Walk x9 x9), x10.IsCycle → (7 : ℕ) ≤ x10.length) → (∀ (x10 x11 : Fin x1), x4.Adj x10 x11 → x10 ∉ x5) → (∃ (x11 : Fin x1) (x12 : Fin x1), x4.Adj x11 x12) → x6 ∉ x5 → (∀ (x13 : Fin x1 → Bool), x7 x13 = Bool.true ↔ (∃ x14 ∈ x5, x13 x14 = Bool.true) ∨ ∃ (x14 : Fin x1) (x15 : Fin x1), (x4.deleteEdges (x4.incidenceSet x6)).Adj x14 x15 ∧ x13 x14 = Bool.true ∧ x13 x15 = Bool.true) → (∀ (x14 : Finset (Fin x1)), (∀ (x15 x16 : Fin x1), (x4.deleteEdges (x4.incidenceSet x6)).Adj x15 x16 → x15 ∈ x14 ∨ x16 ∈ x14) → x2 ≤ x14.card) → PEqualNP.MetaComplexity.HasCircuitSize x1 x7 x3 → x5.card + (x4.deleteEdges (x4.incidenceSet x6)).edgeSet.ncard + x2 ≤ x3 + (1 : ℕ)) := by
  classical
  intro peel floor n k s G A v f cubic girth isolated edge hv spec cover hasCircuit
  let H := G.deleteEdges (G.incidenceSet v)
  have hAdj (i j : Fin n) : H.Adj i j ↔ G.Adj i j ∧ i ≠ v ∧ j ≠ v :=
    SimpleGraph.deleteIncidenceSet_adj
  have isolatedH (i j : Fin n) (edgeH : H.Adj i j) : i ∉ A :=
    isolated i j ((hAdj i j).mp edgeH).1
  have degV := cubic v hv
  have positiveV : 0 < (G.neighborSet v).ncard := by omega
  obtain ⟨w, vw⟩ := (Set.ncard_pos (Set.toFinite _)).mp positiveV
  have wApart : w ≠ v := (G.ne_of_adj vw).symm
  have wOutside := isolated w v ((G.adj_comm v w).mp vw)
  have twoNeighbors : 1 < (G.neighborSet w).ncard := by
    rw [cubic w wOutside]
    decide
  obtain ⟨a, wa, b, wb, different⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp twoNeighbors
  have edgeH : ∃ i j, H.Adj i j := by
    by_cases near : a = v
    · exact ⟨w, b, (hAdj w b).mpr ⟨wb, wApart, fun hb => different (near.trans hb.symm)⟩⟩
    · exact ⟨w, a, (hAdj w a).mpr ⟨wa, wApart, near⟩⟩
  have degrees (u : Fin n) : (G.neighborSet u).ncard = 0 ∨ (G.neighborSet u).ncard = 3 := by
    by_cases inside : u ∈ A
    · left
      have empty : G.neighborSet u = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun j h => isolated u j h inside
      simp [empty]
    · exact Or.inr (cubic u inside)
  obtain ⟨t, saved, g, circuit, pure⟩ := peel n s H A f isolatedH edgeH spec hasCircuit
  have lower := floor n k t G v g degrees degV girth pure cover circuit
  change A.card + H.edgeSet.ncard + k ≤ s + 1
  change H.edgeSet.ncard + k ≤ t + 1 at lower
  omega
