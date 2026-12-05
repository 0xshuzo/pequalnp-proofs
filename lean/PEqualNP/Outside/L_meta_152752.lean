import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152752 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421771435671807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
