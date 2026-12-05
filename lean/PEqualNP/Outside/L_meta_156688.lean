import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948974825161097215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
