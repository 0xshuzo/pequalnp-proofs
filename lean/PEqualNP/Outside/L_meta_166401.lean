import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166401 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085089346892009231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
