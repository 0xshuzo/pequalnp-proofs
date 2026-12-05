import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146597 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322298851262464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
