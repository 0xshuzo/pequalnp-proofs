import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168586 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214277877896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
