import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154309 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313185971765248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
