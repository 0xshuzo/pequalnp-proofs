import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164982 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787406241581039440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [8, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
