import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440739275351435946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
