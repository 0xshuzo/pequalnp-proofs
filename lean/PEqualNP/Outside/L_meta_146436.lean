import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914690967029061 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
