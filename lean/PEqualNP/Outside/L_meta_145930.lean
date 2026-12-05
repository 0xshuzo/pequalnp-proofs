import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145930 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249966910992588800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [4, 2]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
