import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144783 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361711902256336655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
