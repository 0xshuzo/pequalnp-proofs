import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143403 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916149568230969088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 3]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
