import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226253101158932640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
