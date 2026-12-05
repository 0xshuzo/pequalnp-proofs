import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451334919651327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
