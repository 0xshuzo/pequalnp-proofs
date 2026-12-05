import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069418795072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 5]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
