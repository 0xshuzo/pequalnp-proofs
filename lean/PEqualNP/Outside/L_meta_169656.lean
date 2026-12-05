import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169656 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2004300595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
