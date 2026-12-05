import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157935 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688448099111141376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
