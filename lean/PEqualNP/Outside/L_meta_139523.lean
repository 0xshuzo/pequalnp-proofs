import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1347442005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
