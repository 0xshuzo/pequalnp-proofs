import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166247 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280379659450880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
