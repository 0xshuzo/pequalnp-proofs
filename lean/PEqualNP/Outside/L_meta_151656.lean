import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446709855705096352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
