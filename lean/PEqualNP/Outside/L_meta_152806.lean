import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048724341392645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
