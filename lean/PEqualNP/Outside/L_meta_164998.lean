import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164998 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280744832270165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
