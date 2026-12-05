import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161053 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727513460981824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [5, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
