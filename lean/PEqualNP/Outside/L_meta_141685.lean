import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141685 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18446744072568683519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 8]⟩], 9⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
