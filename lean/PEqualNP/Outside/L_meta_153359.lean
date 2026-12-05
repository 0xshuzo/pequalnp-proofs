import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153359 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764695485038215168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
