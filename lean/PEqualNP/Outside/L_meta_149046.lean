import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149046 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578450067708392243 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
