import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144089 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967224487182165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
