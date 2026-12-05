import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76283081665741583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
