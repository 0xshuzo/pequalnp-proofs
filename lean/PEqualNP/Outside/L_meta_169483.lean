import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443929276782019845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [8, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
