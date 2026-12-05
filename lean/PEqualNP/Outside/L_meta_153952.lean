import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153952 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818331321958485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
