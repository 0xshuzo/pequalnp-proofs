import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169465 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214278860863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
