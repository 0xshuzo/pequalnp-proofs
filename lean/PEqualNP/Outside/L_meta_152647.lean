import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152647 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33495522230796288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
