import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459002917378588672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 0]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
