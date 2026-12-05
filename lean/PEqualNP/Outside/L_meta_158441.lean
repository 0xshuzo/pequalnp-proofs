import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4900048332820346879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
