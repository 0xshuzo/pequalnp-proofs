import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355223816372224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
