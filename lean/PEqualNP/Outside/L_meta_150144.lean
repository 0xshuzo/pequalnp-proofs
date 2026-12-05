import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158791856819798016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
