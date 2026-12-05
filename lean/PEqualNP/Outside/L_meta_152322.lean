import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152322 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336333669563050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩,
    ⟨.or, [3, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [11, 12]⟩], 13⟩,
    ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
