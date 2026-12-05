import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2315037856128608938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
