import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151653 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (251682560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
