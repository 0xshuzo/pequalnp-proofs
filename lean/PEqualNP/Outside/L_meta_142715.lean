import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142715 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1224997791198098176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
