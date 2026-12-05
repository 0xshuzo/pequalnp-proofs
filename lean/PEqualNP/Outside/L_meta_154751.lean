import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154751 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19140298416324608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 5]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
