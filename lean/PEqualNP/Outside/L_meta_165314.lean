import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165314 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505969514632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [5, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 1]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
