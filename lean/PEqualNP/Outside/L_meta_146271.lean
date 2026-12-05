import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146271 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483955078480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [13, 7]⟩], 14⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
