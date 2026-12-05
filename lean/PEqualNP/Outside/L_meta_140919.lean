import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140919 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364467268972116730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
