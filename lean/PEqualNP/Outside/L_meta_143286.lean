import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143286 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17733194115710976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
