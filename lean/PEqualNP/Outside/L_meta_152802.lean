import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2290657962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
