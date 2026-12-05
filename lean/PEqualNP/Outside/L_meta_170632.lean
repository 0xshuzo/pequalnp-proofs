import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446481659797700607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
