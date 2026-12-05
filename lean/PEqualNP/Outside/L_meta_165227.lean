import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165227 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966855152435440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
