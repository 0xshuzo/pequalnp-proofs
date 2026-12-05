import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169231 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603026366464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 4]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
