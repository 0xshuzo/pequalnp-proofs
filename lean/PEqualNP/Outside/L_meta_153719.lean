import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153719 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882640097517728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
