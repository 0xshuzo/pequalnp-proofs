import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146178 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
