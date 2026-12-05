import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169494 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (251989765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
