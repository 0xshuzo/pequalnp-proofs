import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168181 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16561393831695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
