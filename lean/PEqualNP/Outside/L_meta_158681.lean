import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158681 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757186639571652367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
