import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164914 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14702225320573438088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 1]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
