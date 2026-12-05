import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164957 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18080528503105319136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
