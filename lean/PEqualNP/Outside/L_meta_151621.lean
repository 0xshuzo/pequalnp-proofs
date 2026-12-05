import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151621 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738210810818560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 8]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
