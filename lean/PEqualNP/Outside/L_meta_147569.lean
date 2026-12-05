import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147569 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906287127200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
