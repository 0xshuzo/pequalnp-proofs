import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156896 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073440063439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
