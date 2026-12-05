import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140332 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723402415575534250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
