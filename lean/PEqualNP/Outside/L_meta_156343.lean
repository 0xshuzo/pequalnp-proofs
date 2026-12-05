import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709491477 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [11, 5]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
