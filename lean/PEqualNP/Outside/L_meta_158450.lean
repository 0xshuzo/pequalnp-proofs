import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158450 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948897600373382621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
