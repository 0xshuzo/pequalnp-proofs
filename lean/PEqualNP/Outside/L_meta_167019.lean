import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281105609544960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
