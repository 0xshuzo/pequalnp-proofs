import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150127 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12317044593713409740 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
