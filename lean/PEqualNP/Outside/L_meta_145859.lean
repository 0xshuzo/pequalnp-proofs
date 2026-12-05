import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145859 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073704308650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
