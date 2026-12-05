import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529496516750278655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
