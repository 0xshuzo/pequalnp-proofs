import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57685860384829692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [3]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
