import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157741 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2814749778247680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
