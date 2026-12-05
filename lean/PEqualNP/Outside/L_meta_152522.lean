import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521677616172224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
