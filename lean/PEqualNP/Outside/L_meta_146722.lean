import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138663668 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
