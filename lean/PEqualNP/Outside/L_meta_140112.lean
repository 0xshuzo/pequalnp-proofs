import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140112 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158509299444218879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
