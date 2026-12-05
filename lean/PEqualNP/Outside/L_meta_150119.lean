import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479709882486671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
