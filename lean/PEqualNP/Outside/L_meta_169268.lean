import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169268 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15417499336115090933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
