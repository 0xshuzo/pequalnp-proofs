import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255540580488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 1]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
