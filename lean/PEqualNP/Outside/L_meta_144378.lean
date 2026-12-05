import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144378 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23944429795873109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
