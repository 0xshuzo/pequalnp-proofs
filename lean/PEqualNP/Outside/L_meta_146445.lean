import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294901964 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
