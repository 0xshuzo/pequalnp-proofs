import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164665 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578572591318409890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
