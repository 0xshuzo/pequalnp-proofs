import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157106325554397184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
