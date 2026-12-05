import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169910 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708384686080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [10, 6]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
