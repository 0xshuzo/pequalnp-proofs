import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153914 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770586176599024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
