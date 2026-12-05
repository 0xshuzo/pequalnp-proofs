import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140716 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17361641480868913376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [2, 7]⟩], 8⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp
  · decide +kernel
