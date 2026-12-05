import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155592 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4283760640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
