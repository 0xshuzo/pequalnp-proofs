import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166844 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602446198101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
