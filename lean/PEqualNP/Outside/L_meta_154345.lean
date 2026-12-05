import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152641064717250800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
