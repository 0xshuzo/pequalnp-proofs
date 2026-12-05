import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155227 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687994321554686 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [10, 1]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
