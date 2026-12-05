import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169243 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670572411373768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
