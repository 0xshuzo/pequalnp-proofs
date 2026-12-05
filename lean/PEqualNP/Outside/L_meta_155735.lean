import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155735 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610271371340024320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 8]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
