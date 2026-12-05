import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170868 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987159505517268189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
