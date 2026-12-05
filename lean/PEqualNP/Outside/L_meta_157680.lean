import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157680 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102336942800895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
