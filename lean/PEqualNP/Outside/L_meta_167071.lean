import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167071 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462667451269120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
