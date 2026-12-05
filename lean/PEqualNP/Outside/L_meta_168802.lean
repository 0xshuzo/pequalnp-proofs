import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870274523031369727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 1]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
