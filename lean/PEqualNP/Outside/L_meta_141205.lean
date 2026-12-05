import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141205 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063273453090303180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 1]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
