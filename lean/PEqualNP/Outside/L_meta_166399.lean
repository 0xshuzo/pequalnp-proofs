import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166399 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892594661031935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
