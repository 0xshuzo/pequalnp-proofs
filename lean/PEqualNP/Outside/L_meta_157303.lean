import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157303 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480591036496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 2]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
