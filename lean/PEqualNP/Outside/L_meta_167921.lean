import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167921 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125159377608437760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 3]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
