import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152419 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987028659911262208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 5]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
