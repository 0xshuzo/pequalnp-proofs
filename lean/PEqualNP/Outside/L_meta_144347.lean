import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483949862912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
