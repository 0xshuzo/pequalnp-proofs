import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158806 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (307375365817648196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
