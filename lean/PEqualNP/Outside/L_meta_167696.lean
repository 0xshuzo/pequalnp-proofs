import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167696 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432371038664585164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 1]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
