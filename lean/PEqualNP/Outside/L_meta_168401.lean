import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18075472910071365632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 5]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
