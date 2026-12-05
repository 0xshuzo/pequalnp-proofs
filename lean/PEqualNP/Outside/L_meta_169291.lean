import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169291 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9261793957581981832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 6]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
