import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158822 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608499332443209728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
