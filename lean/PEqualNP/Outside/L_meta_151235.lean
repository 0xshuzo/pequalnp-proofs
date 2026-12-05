import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151235 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699993274446306560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [9, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
