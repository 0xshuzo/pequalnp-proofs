import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518678120824831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
