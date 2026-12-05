import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152140 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250148970490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨({ gates := [⟨.or, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 0]⟩, ⟨.or, [9, 4]⟩], output := 10 } : PEqualNP.CircuitLowerBounds.Circuit),
    ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
