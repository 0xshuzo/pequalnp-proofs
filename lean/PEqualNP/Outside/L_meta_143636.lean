import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635893534704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
