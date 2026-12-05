import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154878 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738571873157375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 5]⟩,
    ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
