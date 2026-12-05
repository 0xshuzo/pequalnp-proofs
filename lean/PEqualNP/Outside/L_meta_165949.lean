import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165949 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518896895733760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
