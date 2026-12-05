import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169977 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (858993411 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
