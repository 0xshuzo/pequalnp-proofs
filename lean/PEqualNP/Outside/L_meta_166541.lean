import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166541 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838863985356221098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 0]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
