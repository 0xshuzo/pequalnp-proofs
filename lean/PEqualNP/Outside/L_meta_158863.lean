import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158863 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777222884524289 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
