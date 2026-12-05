import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143788 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344486871501832192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
