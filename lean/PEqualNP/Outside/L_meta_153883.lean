import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153883 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529215049021272064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [2, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [1]⟩,
                      ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 7]⟩,
                      ⟨.and, [11, 6]⟩], output := 12 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
