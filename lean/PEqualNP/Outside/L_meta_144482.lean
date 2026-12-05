import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144482 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189081395295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
