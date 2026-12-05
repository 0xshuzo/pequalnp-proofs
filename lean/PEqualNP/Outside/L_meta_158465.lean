import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158465 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046597000014348352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [10, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
