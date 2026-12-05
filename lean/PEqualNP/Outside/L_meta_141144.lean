import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518897164091392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 4]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
