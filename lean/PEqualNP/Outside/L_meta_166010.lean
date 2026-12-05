import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166010 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073625332394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 6]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
