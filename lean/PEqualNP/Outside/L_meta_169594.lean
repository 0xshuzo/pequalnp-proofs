import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169594 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446471983236319487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 4]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
