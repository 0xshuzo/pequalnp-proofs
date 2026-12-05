import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859431345920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
