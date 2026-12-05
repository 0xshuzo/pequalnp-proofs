import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139476 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987979559083704319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
