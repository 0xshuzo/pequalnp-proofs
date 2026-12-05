import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156821 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408462892751978352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 3]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
