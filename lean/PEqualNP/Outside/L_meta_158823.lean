import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158823 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889312360277000384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
