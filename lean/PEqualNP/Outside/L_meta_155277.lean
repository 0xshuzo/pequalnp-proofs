import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155277 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446731931837005052 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
