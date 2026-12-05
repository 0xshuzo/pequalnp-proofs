import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168318 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069431296085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
