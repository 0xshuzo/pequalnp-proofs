import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166299 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497848720467445832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
