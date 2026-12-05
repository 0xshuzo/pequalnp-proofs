import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574445246278312096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
