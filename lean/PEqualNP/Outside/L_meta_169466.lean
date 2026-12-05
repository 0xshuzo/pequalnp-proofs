import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743060097269523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
