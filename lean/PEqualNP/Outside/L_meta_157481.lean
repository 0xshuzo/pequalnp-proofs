import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043208458058683 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [9, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
