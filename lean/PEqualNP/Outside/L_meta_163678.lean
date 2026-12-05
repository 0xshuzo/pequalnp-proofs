import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163678 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3603154580642265600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
