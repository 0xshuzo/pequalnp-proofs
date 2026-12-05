import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165331 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295577539709020832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 0]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
