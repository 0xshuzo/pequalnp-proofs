import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142581 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870556004316409856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 3]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
