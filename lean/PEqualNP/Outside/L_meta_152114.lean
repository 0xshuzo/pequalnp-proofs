import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152114 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900871475199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩,
                        ⟨.or, [8, 1]⟩, ⟨.or, [9, 0]⟩], output := 10 },
          ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
