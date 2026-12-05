import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071014711210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 5]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
