import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158311 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961134384033450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 0]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
