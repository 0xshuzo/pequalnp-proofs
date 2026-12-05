import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073655872716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
