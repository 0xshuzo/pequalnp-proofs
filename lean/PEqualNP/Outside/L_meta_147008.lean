import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147008 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739619828465664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 5]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
