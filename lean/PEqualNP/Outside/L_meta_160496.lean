import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3473172737277554943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
