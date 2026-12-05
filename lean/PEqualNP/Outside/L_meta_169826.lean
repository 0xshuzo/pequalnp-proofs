import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169826 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492869290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [12, 4]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
