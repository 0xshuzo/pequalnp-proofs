import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169800 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373277983515012842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
