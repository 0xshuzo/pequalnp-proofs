import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757382012143140864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
