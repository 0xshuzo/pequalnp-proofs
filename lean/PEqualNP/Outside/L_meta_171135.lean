import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171135 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (84346631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
