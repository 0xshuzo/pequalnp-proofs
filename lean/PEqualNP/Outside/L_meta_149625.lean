import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18391574136447827771 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
