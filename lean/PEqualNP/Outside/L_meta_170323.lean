import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (787579002338282222 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
