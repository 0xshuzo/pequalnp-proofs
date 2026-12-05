import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169304 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16711872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
