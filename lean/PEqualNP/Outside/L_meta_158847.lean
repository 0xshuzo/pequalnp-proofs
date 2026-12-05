import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158847 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (73468331897979663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
