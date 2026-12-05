import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171035 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427322278837157882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 6]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
