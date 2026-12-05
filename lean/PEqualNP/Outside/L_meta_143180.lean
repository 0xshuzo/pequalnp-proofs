import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143180 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766170285080575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.and, [5, 0]⟩, ⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 7]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
