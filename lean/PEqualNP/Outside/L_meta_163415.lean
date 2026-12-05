import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072563108522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 5]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
