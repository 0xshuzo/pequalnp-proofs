import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157654 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086035220561920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
