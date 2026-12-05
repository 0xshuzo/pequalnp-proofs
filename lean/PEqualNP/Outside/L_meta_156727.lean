import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156727 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432069608384431365 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
