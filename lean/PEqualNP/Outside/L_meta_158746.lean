import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158746 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444773684444463040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
