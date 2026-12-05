import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483949875200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
