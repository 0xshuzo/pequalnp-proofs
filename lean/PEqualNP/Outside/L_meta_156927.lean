import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156927 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072850508876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 5]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
