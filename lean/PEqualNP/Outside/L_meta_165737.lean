import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6655282655423909968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
