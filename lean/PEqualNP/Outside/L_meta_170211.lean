import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365599787422843120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
