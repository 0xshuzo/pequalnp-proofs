import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171137 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446369874683800490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 9]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
