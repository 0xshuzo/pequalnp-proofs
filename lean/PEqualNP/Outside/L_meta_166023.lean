import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45037027076342000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 8]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
