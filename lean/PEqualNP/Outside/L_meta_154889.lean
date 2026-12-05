import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154889 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658117352662674090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
