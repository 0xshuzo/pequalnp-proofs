import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151666 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3526319333685854400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
