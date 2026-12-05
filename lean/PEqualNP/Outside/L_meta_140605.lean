import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374311181117467306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [2, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
