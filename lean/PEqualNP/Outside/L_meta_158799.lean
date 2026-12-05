import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158799 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16492758306560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
