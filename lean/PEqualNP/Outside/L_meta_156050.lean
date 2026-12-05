import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156050 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629771061636907200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
