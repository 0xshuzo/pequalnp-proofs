import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161811 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582321230185296896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 3]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
