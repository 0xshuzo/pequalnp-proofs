import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150203 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (730144440480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
