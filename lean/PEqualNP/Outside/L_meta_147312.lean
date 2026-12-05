import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147312 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382490926011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
