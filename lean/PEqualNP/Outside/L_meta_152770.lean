import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152770 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467963924060604552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
