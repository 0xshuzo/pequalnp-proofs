import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168371 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743803125235648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
