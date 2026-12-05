import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168295 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124615114889822463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
