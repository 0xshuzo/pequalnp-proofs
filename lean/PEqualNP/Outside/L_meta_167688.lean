import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422817605466914611 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
