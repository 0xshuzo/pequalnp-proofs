import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93462783328255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
