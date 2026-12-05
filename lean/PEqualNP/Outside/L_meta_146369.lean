import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880404842766165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
