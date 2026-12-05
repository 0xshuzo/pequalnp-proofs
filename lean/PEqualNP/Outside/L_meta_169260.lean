import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169260 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52776558146304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
