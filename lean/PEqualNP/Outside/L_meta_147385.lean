import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147385 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214579815423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
