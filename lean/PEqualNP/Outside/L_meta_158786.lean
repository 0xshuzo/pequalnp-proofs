import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158786 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723401732491575055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
