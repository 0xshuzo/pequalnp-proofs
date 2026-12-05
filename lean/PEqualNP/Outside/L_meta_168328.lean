import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168328 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686903147216896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
