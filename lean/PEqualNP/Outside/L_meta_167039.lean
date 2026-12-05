import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167039 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755119997463295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [8, 11]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
