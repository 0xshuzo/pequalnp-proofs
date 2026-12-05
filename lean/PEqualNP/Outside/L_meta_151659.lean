import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151659 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4971917910386658559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
