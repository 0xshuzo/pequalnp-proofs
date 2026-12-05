import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158932 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441375076506725612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
