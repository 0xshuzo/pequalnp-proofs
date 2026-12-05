import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610592768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
