import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451334060670924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 1]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
