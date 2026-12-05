import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154673 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675218770911035391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
