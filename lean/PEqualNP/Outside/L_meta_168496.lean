import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (269545712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
