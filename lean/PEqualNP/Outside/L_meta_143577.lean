import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143577 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (1085102592571211775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [7]⟩], 8⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp
  · decide +kernel
