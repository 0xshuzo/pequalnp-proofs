import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169381 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11600991165129687040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
