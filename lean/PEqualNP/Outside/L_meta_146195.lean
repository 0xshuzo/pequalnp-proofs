import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146195 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68398419340689408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
