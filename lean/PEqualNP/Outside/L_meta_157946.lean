import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157946 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462599591851895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
