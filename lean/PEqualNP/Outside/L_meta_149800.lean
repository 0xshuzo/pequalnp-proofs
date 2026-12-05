import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149800 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (37529424240672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
