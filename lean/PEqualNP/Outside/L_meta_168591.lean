import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168591 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432069608368047365 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
