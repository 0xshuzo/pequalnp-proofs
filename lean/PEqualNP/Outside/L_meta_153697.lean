import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153697 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746714514507169791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
