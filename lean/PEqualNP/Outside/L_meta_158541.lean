import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062524866929674240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
