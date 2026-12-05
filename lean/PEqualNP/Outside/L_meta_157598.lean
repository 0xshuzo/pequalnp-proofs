import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157598 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2814749767106560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
