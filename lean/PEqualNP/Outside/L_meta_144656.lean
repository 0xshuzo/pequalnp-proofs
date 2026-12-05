import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988956007202815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
