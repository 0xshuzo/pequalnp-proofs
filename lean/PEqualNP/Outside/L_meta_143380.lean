import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914820363471342796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 1]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
