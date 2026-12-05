import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143232 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532142843297791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
