import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152328 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098608082876828219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
