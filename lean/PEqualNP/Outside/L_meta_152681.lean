import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152681 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014673391600007935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
