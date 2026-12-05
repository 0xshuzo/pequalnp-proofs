import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147850 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (384219205911970884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
