import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152532 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557502082176745471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
