import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884634382335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 2]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
