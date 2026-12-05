import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149003 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222192511339727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
