import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157804 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073416535688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 5]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
