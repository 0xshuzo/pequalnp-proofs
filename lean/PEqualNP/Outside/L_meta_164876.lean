import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164876 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373840940913175208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
