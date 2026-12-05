import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147380 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4635682036149207104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
