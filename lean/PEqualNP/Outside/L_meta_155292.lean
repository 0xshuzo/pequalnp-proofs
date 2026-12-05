import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155292 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14846905624432397824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
