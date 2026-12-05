import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158255 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9982791526310739968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
