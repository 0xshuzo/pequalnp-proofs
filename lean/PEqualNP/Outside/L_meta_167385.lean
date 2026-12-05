import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738310159466561280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 7]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
