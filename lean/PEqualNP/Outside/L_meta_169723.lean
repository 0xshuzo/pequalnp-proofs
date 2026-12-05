import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169723 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68118018121662714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
