import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170564 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1383505804705014306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
