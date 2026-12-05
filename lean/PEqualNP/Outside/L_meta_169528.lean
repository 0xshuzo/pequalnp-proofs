import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (196610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
