import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135747465198 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 0]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
