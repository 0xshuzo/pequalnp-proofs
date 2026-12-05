import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72564490390064389 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
