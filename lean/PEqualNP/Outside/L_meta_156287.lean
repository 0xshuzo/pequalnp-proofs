import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156287 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709486175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
