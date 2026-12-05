import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147652 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674993371883044608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
