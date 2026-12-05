import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153384 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083132207344189184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
