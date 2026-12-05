import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152657 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (134742016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
