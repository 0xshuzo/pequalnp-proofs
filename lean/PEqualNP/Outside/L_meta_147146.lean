import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147146 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (940424454508187407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
