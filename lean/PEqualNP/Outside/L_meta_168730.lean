import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168730 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361699764594527436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
