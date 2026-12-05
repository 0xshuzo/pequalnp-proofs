import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152797 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755120570903210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 0]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
