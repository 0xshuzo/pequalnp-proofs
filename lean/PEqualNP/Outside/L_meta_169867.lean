import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169867 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738339928197320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [4, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
