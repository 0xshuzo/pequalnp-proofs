import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152657618058027007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
