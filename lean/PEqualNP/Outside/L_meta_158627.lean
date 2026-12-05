import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158627 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445612654769470202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
