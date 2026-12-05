import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635034737856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
