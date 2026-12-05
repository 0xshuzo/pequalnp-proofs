import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446709984570835199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
