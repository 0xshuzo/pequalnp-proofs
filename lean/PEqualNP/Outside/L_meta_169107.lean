import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169107 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362204439682412794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
