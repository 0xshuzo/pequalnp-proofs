import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152807 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689424456846956031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
