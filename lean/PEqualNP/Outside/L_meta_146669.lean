import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146669 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766965404739829760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
