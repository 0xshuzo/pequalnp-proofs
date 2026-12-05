import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169218 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (252444672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
