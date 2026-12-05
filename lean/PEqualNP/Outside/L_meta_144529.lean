import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144529 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653254006596759792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
