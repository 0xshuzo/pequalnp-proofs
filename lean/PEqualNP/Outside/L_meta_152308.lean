import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152308 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263652579977898 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩,
      ⟨.or, [8, 1]⟩, ⟨.and, [9, 0]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
