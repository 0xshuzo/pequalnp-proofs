import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165411 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14178739000852152319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
