import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153683 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859415748556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
