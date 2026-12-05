import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157862 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565876511449891 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
