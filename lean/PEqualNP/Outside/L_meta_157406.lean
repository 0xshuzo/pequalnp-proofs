import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157406 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433514547923975936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 3]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
