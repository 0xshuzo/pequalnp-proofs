import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153374 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1148153949441691631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
