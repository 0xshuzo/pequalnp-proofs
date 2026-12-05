import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150151 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (327935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
