import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151729482538352895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 10]⟩, ⟨.not, [13]⟩], 14⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
