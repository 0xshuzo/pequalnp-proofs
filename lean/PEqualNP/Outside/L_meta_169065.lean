import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527405910027927483 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [12, 11]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
