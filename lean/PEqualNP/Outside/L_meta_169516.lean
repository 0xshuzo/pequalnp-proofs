import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169516 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086732081794134784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
