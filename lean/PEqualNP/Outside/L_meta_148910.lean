import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148910 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6869490631783568725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 7]⟩], 11⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
