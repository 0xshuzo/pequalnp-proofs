import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164869 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14477604859483783168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 5]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
