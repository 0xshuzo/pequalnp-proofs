import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143187 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919281870686178508 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
