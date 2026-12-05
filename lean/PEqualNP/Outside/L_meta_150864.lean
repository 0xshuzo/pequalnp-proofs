import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150864 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45036683476861056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
