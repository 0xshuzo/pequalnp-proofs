import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13524515293961977600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
