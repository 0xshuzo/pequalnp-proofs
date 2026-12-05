import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506654955788566527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
