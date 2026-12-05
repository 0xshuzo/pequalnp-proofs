import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (657930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
