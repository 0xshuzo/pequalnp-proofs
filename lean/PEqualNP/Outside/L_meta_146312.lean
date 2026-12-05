import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146312 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373185281176152224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 6]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
