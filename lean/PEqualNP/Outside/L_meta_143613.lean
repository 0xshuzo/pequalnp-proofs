import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700864190403925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
