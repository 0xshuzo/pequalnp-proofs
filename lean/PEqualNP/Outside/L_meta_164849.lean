import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164849 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838300887083122688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [5, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [8, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
