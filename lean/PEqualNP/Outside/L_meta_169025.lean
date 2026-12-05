import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427378598747832319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
