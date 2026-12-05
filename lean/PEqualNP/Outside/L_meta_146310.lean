import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1383555059676307455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
