import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152303 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441375076823387340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 2]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 6]⟩], 11⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
