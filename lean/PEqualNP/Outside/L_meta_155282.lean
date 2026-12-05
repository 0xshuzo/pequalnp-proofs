import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155282 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14180925708289459404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
