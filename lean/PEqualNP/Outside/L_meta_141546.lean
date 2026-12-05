import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141546 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2004287488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
