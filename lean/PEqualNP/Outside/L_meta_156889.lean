import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156889 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920371757315510159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
