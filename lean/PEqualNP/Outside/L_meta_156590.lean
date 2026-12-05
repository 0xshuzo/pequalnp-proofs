import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156590 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18434922124684951551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
