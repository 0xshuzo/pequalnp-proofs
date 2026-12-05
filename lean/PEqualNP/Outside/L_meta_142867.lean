import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142867 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684563670559358975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
