import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168436 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612320720337843 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
