import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169936 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678305661765611600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
