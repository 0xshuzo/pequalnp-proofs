import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164697 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073705418944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 5]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
