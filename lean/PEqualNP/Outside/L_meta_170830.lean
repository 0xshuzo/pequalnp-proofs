import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170830 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445830107902820544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 9]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
