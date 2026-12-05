import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043205750528602 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [9, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
