import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158653 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073424269054 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 0]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
