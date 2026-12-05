import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401708077425360895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
