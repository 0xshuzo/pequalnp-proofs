import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145489 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914689889076485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
