import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154311 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555089643143423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
