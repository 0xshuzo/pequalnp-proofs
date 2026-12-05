import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926074183422 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
