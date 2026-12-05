import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374914082856767232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
