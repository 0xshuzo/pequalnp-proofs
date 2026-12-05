import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167260 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196671613442654208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [11, 4]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
