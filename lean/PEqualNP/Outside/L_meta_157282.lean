import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157282 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (288006072357041151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
