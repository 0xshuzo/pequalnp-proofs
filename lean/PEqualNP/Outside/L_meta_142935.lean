import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142935 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18691697676544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
