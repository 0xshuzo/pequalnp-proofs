import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14178673876262977536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
