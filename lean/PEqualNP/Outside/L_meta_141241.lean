import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141241 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18230849472282295552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[⟨.not, [0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [3, 8]⟩], 9⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
