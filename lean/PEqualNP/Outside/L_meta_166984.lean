import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166984 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081724841310031616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
