import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150298 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069430313152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
