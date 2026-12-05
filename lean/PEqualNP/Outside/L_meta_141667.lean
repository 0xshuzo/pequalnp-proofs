import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141667 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709550847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 2]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
