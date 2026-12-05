import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168654 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658036889890735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
