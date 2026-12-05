import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155704 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
