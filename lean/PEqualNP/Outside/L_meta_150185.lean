import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150185 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073693953792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
