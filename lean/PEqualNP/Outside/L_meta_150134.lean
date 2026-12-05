import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150134 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13816762186090872832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
