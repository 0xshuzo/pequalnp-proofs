import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863666171904010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
