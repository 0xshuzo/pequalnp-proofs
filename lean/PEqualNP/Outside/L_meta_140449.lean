import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420002855688666880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
