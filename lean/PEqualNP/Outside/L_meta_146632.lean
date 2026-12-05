import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463696818340095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
