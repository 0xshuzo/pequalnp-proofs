import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140380 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17363054375055259125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨⟨[⟨.and, [3, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩], 9⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
