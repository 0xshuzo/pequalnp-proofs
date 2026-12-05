import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12369981905326637313 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
