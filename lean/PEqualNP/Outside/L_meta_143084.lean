import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143084 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2852126720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
