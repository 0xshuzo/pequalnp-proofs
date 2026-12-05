import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152687 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057589754167295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
