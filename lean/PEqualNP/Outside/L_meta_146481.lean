import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785074609651712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
