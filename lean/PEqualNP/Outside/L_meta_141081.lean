import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141081 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18446744069414606165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨⟨[⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 7]⟩], 8⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp
  · decide +kernel
