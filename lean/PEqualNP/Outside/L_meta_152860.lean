import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (796855659067867136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 5]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
