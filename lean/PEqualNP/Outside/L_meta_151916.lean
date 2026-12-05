import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542124705469909 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
