import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361553035129520128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
