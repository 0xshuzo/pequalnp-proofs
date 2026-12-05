import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (263887085633535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
