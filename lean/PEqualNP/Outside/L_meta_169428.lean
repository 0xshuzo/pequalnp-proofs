import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169428 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12611678767783284495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
