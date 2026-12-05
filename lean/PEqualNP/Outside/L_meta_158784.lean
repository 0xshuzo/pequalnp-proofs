import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158784 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221746283048135932 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 1]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
