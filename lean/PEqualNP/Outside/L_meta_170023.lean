import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574251045037670570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
