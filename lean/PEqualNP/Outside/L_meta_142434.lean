import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142434 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1442775040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [4, 9]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
