import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158860 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740766534270205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
