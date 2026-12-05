import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166937 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681791487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
