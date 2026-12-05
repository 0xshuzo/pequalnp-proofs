import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170555 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433983857816843059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
