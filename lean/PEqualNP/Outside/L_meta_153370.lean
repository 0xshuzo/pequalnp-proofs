import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757432789250862830 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
