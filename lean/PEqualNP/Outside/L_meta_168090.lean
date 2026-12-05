import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168090 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445711997363290111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [2, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [12, 11]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
