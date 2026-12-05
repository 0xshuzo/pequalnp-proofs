import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362784307595531605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
