import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361553172584202400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
