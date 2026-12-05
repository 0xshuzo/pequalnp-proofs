import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226080890351520768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
