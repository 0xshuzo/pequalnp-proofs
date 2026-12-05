import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143434 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (307375364743889988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
