import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289636643001138942 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
