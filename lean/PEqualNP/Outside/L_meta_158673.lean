import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158673 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073699065615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [5, 4]⟩, ⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
