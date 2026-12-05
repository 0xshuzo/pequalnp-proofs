import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169988 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102593920687999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 2]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
