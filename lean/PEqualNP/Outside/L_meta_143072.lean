import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677350834170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 6]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
