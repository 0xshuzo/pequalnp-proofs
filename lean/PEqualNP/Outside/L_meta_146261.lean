import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146261 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18386789538584002474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
