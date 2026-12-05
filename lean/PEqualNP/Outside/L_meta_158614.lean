import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (35407710388223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
