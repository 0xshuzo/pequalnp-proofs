import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574814141019455522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
