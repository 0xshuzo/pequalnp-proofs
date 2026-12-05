import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169178 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987926782525571071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [12, 1]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
