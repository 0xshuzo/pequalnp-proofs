import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158582 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766167432909055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
