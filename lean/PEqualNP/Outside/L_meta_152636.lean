import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689345503318781952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
