import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147362 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1247797611638886737 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [0]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [12, 11]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
