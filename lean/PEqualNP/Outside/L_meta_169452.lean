import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263742201628863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [12, 9]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
