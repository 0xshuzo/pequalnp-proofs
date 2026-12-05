import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152778 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859416207123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
