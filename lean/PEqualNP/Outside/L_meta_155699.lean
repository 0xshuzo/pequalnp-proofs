import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155699 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462584416239616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
