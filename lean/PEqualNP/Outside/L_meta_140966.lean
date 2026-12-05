import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709550330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 2]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
