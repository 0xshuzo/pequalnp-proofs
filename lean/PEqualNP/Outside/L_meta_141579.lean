import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446688883379789277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 1]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
