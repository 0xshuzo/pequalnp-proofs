import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169301 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (562962838323199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
