import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163224 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675218547572736000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
