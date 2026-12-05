import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754017506561622016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [4, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 1]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
