import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145694 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708351000234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 0]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
