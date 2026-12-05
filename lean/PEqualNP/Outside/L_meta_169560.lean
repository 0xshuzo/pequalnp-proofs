import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446685297082084010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 4]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
