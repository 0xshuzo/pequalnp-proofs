import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414584268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
