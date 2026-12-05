import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787390434753945760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
