import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141059 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18446744000695107498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [4, 8]⟩], 9⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
