import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17150250548074639087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
