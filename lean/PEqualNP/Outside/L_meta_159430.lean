import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159430 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (242916611525116927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [3, 7]⟩,
    ⟨.and, [0, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
