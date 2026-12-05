import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169144 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742974400039936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
