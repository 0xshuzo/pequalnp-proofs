import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156563 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1347440640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
