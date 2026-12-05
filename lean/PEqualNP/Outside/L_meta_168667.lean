import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168667 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158672486137593855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
