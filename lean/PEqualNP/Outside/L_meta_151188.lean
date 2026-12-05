import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151188 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043235288907776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 11]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
