import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158895 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (167815680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [10, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
