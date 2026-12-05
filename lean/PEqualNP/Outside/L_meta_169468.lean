import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169468 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526583425856241663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
