import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139814 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446737480934750720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
