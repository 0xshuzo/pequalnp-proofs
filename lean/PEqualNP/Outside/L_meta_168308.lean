import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168308 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6004234345560363859 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
