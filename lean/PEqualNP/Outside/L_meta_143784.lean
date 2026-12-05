import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143784 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776849222369280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
