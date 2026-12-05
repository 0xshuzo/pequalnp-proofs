import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145905 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630840606515 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
