import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168085 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574853690513424384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
