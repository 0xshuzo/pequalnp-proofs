import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154623 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442417087415582720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 9]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
