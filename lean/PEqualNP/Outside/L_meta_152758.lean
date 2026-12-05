import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152758 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71833289639280639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
