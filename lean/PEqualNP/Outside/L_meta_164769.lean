import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164769 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374963560880078076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
