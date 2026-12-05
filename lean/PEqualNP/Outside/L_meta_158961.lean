import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158961 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073473691921 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [8, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
