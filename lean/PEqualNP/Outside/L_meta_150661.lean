import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150661 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3327610422205238348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [8, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
