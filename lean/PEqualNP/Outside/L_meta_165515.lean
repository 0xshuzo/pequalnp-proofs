import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073127941461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
