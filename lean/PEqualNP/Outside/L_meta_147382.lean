import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147382 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446722087436479488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
