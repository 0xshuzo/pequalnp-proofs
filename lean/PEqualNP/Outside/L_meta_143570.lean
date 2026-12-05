import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463693949501440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 5]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
