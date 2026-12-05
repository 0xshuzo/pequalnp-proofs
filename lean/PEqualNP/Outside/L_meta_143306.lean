import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249975707253385216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 3]⟩], 9⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
