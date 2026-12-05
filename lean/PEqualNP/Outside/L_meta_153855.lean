import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153855 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938111029702621936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 2]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
