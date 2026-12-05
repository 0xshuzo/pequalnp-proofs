import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158362 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308991860394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 0]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
