import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143581 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (844442110001151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [8]⟩], 9⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
