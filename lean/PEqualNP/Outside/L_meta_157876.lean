import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157876 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674937300229226496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
