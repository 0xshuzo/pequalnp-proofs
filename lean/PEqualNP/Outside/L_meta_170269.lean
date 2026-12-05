import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259548201348014112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 7]⟩], 12⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
