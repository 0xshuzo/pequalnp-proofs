import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152312 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47850746057523200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
