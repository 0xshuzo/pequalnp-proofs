import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143652 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859427217339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 3]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
