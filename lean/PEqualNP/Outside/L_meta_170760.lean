import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170760 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14701943839011569671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
