import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152971 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709551377 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
