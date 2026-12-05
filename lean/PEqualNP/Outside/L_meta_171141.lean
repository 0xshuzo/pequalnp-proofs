import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171141 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1364218192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
