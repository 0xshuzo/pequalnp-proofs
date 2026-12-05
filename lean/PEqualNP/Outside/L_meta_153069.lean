import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153069 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335612469247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
