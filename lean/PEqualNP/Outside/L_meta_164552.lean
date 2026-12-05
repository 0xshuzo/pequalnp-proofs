import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164552 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465782732363434112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [12, 1]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
