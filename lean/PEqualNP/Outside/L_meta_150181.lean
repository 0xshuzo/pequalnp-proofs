import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150181 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (206966894640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
