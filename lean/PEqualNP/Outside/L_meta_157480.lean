import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295013902527268864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
