import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152769 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4279176975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
