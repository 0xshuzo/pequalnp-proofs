import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158871 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920389418212646687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
