import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432951588572024526 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
