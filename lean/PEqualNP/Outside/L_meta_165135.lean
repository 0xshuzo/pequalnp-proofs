import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165135 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288259088665411549 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
