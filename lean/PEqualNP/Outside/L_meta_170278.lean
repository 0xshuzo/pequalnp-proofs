import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401707387293552720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [7, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
