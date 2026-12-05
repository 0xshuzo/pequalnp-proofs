import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158704 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4971767576783748932 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
