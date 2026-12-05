import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709420509 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
