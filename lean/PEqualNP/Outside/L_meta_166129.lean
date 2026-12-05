import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (63051356866347168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 2]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
