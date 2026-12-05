import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612320719223722 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
