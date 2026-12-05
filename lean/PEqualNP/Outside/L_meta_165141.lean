import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165141 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361471121260609535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 6]⟩], 13⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
