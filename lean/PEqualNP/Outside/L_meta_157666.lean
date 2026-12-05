import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157666 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777217431976959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 9]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
