import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167820 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038428546443389482 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
