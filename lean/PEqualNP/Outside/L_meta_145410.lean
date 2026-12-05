import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957562467527740620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
