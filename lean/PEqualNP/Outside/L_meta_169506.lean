import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602088284160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
