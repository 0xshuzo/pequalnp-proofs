import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143659 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424225730627874735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 8]⟩], 10⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
