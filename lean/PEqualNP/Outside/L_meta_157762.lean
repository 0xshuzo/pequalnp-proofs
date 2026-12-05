import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157762 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655769181884170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 4]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
