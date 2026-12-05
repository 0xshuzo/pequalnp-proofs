import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157199 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427603448871255987 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
