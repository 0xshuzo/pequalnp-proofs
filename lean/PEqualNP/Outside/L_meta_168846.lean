import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168846 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14704195676658454287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
