import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166898 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361377048591859824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 2]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
