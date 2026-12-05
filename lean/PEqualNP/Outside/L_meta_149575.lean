import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432686881969671950 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 9]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
