import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152615 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374761250740554752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
