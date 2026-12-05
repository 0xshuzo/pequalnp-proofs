import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868085372389691148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
