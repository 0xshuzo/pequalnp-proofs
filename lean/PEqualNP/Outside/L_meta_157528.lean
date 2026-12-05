import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659353637607837440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
