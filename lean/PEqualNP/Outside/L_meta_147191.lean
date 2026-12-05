import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147191 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (285225728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
