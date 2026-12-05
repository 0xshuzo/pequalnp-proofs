import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170344 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069481955328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 5]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
