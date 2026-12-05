import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787390434753904640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 5]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
