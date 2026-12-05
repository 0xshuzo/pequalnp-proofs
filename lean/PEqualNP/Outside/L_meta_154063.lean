import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397485952773718015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
