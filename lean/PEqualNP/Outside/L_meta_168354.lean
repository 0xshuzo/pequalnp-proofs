import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168354 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217297582559592192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
