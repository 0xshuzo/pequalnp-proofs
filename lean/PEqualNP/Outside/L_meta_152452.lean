import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207389964036271616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
