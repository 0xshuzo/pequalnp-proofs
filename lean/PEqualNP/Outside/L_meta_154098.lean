import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757381188641406976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 1]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
