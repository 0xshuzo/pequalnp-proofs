import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744039349813247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 4]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
