import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255733783560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [1, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
