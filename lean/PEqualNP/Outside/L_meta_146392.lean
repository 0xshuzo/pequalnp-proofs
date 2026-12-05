import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914694088687615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
