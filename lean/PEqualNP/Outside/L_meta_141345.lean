import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152641125115166975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
