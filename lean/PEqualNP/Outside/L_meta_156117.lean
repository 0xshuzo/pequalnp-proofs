import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521880625680656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
