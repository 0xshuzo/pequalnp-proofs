import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141736 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (365073334357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
