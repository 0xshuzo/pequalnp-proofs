import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145894 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420002854105251840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
