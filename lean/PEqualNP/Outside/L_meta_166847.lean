import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166847 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870556004316348416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
