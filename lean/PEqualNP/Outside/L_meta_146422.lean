import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146422 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974412466045242572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
