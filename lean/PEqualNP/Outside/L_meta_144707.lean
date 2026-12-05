import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392700050313527103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
