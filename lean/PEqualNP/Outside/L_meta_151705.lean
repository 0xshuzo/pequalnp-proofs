import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151705 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187649805560490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
