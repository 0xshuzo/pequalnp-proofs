import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166309 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13906903717396823871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
