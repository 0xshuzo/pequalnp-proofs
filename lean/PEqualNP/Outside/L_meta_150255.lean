import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150255 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125175870120656895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
