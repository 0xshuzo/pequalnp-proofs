import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168377 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462577257021424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 3]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
