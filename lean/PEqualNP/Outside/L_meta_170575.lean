import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727513393610816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
