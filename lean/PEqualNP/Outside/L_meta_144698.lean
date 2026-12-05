import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144698 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411522243559423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
