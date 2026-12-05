import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164843 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363065413373526015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
