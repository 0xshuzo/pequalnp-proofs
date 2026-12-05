import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158795 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69270289530624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 3]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
