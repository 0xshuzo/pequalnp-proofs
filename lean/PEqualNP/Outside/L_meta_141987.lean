import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709546218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 4]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
