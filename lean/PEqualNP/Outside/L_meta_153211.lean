import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080968729497460565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
