import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073541776885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
