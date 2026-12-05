import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157467 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446731931836957764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
