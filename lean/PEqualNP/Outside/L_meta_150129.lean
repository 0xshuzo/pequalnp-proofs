import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72020206364384767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
