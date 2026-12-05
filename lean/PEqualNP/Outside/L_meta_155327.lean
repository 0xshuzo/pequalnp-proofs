import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155327 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258955009036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 1]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
