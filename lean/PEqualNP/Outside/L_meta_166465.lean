import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166465 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057589995605775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 10]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
