import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143793 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573190607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
