import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171295 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (847736417026047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
