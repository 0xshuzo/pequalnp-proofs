import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739886116437040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 4]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
