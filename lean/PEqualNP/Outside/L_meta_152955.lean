import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152955 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527687088651894715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
