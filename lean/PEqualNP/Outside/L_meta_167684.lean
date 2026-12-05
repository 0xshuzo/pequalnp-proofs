import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167684 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526319332864819200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
