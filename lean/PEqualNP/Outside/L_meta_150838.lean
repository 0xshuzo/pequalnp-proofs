import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150838 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610271373521095680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
