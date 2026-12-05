import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (149533581410304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
